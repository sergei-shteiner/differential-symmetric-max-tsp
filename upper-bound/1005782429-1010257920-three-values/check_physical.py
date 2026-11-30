"""Test the connected 126-edge block, its direct orientation and majority rounding."""
from collections import Counter
from pathlib import Path
from random import Random
import sys

HERE = Path(__file__).resolve().parent
UPPER = HERE.parent
BINARY = UPPER / "130686684449-131235840000-two-values"
sys.path.insert(0, str(UPPER / "85145831-85524480-mixed-ports-three-values"))
from check_contact import MODES, discrepancies
from check_wiring import D, R, Graph, pair


def decoded_tour(graph, tour, rows, witnesses, part_size=42):
    """Compute the charged pins from the received city ordering and stored witnesses."""
    reward, odd, broken = graph.decode(tour)
    exterior = [[0]*4 for _ in graph.port]
    for u,v in zip(tour, tour[1:]+tour[:1]):
        edge = graph.edge_info.get(pair(u,v))
        if edge and edge[1][0] != "i":
            for city in (u,v):
                exterior[city//8][city%8] += 1
    modes = []
    votes = Counter()
    for i, degree in enumerate(exterior):
        mode = min(range(2), key=lambda j: discrepancies(degree, MODES[j])
                   if graph.is_contact[i] else (sum(abs(a-b) for a,b in zip(degree,MODES[j])),))
        modes.append(mode)
        if graph.is_contact[i]:
            votes[graph.local_var[i],mode] += 1
    assignment = {v:int(votes[v,1]>votes[v,0]) for v in graph.var}
    changes = sum(modes[i] != assignment[graph.local_var[i]] for i in graph.slot)
    marked = [0]*16
    for offset in range(16):
        for u,v,c in rows:
            if assignment[c-1] ^ ((offset & c).bit_count()%2):
                marked[offset] ^= (1 << u) | (1 << (part_size+v))
    pins = sum(witnesses[mask].bit_count() for mask in marked)
    assert broken == sum(modes[a] != modes[b] for a,b in graph.rail)
    assert odd == sum(sum(modes[graph.contact[i]] ^ graph.slots[i][3] for i in slots)%2
                      for slots in graph.hubs.values())
    assert pins <= odd+changes
    # This finite exercise checks expansion for the decoded modes on this sample;
    # the reduction's uniform expansion certificate is a separate computation.
    assert graph.signal_price*changes <= graph.rail_price*broken
    assert reward + graph.signal_price*pins <= graph.H
    return changes, pins


def check_physical_block(edge_file=None, part_size=42, *, rail_price=R, signal_price=D):
    path = Path(edge_file) if edge_file is not None else BINARY / "parity_edges.txt"
    rows = [tuple(map(int,line.split())) for line in path.read_text().splitlines()]
    witnesses = dict(tuple(map(int,line.split())) for line in
                     path.with_name("pin_witnesses.txt").read_text().splitlines())
    assert len(rows)==3*part_size and len(witnesses)==2048
    slots = [((s,u),(s,part_size+v),c-1,(s & c).bit_count()%2)
             for s in range(16) for u,v,c in rows]
    graph = Graph(slots, 126101, girth=4, rail_price=rail_price, signal_price=signal_price)
    assert graph.n==16*len(rows)*36 and graph.H==16*len(rows)*(9*signal_price+63*rail_price)
    rng = Random(126)
    samples = []
    for word in (0, 1, 0x5555, 0x7fff):
        tour, _, _ = graph.witness([(word>>j)&1 for j in range(15)])
        samples.append(decoded_tour(graph, tour, rows, witnesses, part_size))
        for _ in range(5):
            lo, hi = sorted(rng.sample(range(graph.n), 2))
            tour[lo:hi] = reversed(tour[lo:hi])
            samples.append(decoded_tour(graph, tour, rows, witnesses, part_size))
    # Force a positive edge on the second signal port of a contact. A wholly
    # random tour can use no such edge and decode every contact to mode zero.
    first, second = next(edge for edge, (_,kind) in graph.edge_info.items()
                         if kind[0] == "h" and any(v%8 == 2 for v in edge))
    other = [i for i in range(graph.n) if i not in (first,second)]
    rng.shuffle(other)
    samples.append(decoded_tour(graph, [first,second]+other,rows,witnesses,part_size))
    assert len(samples)==25 and any(c for c,_ in samples) and any(p for _,p in samples), samples
    print(f"{graph.n} physical cities, prices 0/{rail_price}/{signal_price}, direct even orientation, 16 offsets, "
          "4 coherent and 21 altered or arbitrary tours. Majority, pin damage and physical charge checked.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check_physical_block()
