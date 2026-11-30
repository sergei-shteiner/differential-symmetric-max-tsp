"""Reproduce the three-price ceiling using the 63-contact component."""
from fractions import Fraction
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from random import Random
import sys

HERE = Path(__file__).resolve().parent
UPPER = HERE.parent
BINARY = UPPER / "21781137407-21872640000-two-values"
MIXED = UPPER / "85145831-85524480-mixed-ports-three-values"
LAST_CIRCLES = UPPER / "87177447-87556096-three-values"
sys.path.insert(0, str(MIXED))
import check_contact
import check_wiring


def check_absolute_degrees(forests):
    profiles = 0
    for mask, degree in forests:
        heavy = sum(mask >> i & 1 for i in check_contact.HEAVY)
        for d in product(range(3), range(2), range(3), range(2)):
            if any(internal + exterior > 2 for internal, exterior in zip(degree, d)):
                continue
            signal_error, rail_error = min(
                (abs(d[0]-m[0]) + abs(d[2]-m[2]), abs(d[1]-m[1]) + abs(d[3]-m[3]))
                for m in check_contact.MODES)
            assert 2*heavy + d[0] + d[2] + signal_error <= 9
            assert 2*mask.bit_count() + sum(d) + signal_error + rail_error <= 16
            profiles += 1
    assert profiles == 5303
    print(f"Both absolute-degree inequalities hold on all {profiles} mixed contact states.")


def check_physical_block(path):
    edges = [tuple(map(int, line.split())) for line in path.read_text().splitlines()]
    lifted, _ = check_wiring.double_cover([(u, 21+v) for u, v, _ in edges])
    labels = [c for _, _, c in edges] * 2
    assert len(lifted) == 126 and len(set(labels)) == 15
    slots = [((offset, u), (offset, v), label-1, (label & offset).bit_count() % 2)
             for offset in range(16) for (u, v), label in zip(lifted, labels)]
    graph = check_wiring.Graph(slots, 63163, girth=4)
    assert graph.n == 72576 and graph.H == 32 * 493290
    rng = Random(63)
    for word in (0, 0x5555, 1, 0x7fff):
        assignment = [(word >> k) & 1 for k in range(15)]
        tour, _, _ = graph.witness(assignment)
        for _ in range(5):
            lo, hi = sorted(rng.sample(range(graph.n), 2))
            tour[lo:hi] = reversed(tour[lo:hi])
            graph.decode(tour)
    graph.decode(rng.sample(range(graph.n), graph.n))
    print(f"{graph.n} cities; 16 offsets, 4 coherent assignments and 21 edited or arbitrary tours.",
          flush=True)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    helper = UPPER / "362447675-364019712-three-values" / "verify_record.py"
    spec = spec_from_file_location("wheel_record", helper)
    shared = module_from_spec(spec)
    spec.loader.exec_module(shared)
    record = shared.load("component_record", shared.BASE / "verify_record.py")
    component = shared.load("component_certificate", BINARY / "verify_binary.py")
    wheel = shared.load("wheel_kernel", shared.BASE / "verify_wheel.py")
    period = shared.load("period_seven", shared.CIRCLES / "verify_expansion.py")
    coarse_dir = UPPER / "679671907-682622976-three-values"
    coarse = shared.load("four_ranges", coarse_dir / "verify_circles.py")
    refined = shared.load("refined_circles", LAST_CIRCLES / "verify_circles.py")
    expansion = refined.check(shared.CIRCLES / "expansion_low.txt", LAST_CIRCLES / "circle_refinements.txt",
                              coarse, period, wheel)
    pins = record.check_graph(BINARY, "component_graph.lean", "pin_witnesses.txt")
    assert pins == Fraction(1525, 7168) and expansion == Fraction(163, 101)
    ceiling = 1 - pins / (9 + 63/expansion)
    shared.compare(HERE, "component_mixed.lean", ceiling, Fraction(85145831, 85524480), record)
    check_absolute_degrees(check_contact.main())
    check_physical_block(BINARY / "parity_edges.txt")
    old_graph = UPPER / "696997416973-699924480000-two-values" / "doubled_graph.lean"
    modules = [BINARY / "component_kernel.lean",
               UPPER / "1621736621-1628741632-three-values" / "uniform_selector.lean",
               old_graph, MIXED / "contact_core.lean", MIXED / "mixed_bound.lean",
               MIXED / "wiring_budget.lean", HERE / "component_mixed.lean"]
    def audit(*args):
        component.audit_kernel(shared.audit_axioms, *args)

    record.verify_lean(modules, audit=audit, graph=BINARY / "component_graph.lean",
                       binary_arithmetic=BINARY / "component_binary.lean")


if __name__ == "__main__":
    main()
