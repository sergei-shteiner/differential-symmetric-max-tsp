"""Verify extraction, all archived components, matching witnesses and the binary ceiling."""
from collections import Counter
from fractions import Fraction
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
UPPER = HERE.parent
OLD = UPPER / "696997416973-699924480000-two-values"
BASE = UPPER / "14520871599-14581760000-two-values"
ARCHIVE = (
    UPPER / "4699111-4718592-parity-graph" / "rewired_edges.txt",
    UPPER / "1566361-1572864-parity-graph" / "parity_edges.txt",
    BASE / "parity_edges.txt",
    UPPER / "11616661281-11665408000-two-values" / "parity_edges.txt",
    UPPER / "3915717511-3932160000-two-values" / "parity_edges.txt",
    OLD / "parity_edges.txt",
)


def load(name, file):
    spec = spec_from_file_location(name, file)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def read_edges(path):
    return [tuple(map(int, line.split())) for line in path.read_text().splitlines()]


def components(edges):
    size = 1 + max(max(u,v) for u,v,_ in edges)
    neighbours = [set() for _ in range(2*size)]
    for u,v,_ in edges:
        neighbours[u].add(size+v)
        neighbours[size+v].add(u)
    visited = set()
    for root in range(size):
        if root in visited:
            continue
        vertices = [root]
        visited.add(root)
        for v in vertices:
            for w in neighbours[v] - visited:
                vertices.append(w)
                visited.add(w)
        left = {v:i for i,v in enumerate(sorted(v for v in vertices if v<size))}
        right = {v-size:i for i,v in enumerate(sorted(v for v in vertices if v>=size))}
        assert len(left)==len(right) and left
        yield root, [(left[u],right[v],c) for u,v,c in edges if u in left]


def pin_mean(edges, record):
    size = 1+max(u for u,_,_ in edges)
    adj = [set() for _ in range(size)]
    columns = [0] * 15
    for u,v,c in edges:
        adj[u].add(v)
        columns[c-1] ^= (1<<u) | (1<<(size+v))
    words = [0]
    for mask in columns:
        words += [v^mask for v in words]
    count = Counter(words)
    weighted = sum(k*record.maximum_pins(mask, adj) for mask,k in count.items())
    return Fraction(weighted,len(edges)*len(words))


def check_history(record):
    target = read_edges(HERE / "parity_edges.txt")
    proportions = []
    first = UPPER / "4699111-4718592-parity-graph"
    repeated = load("component_first_labels", first / "vector_label_certificate.py").EDGES
    def distinct_labels(masks):
        pairs = [(u,v) for u,mask in enumerate(masks)
                 for v in range(len(masks)) if mask & (1<<v)]
        return [(u,v,i) for i,(u,v) in enumerate(pairs,1)]
    early = [
        ("K3,3", distinct_labels([7,7,7]), Fraction(5,24)),
        ("ten-vertex cycle-space test", distinct_labels([25,7,22,14,25]), Fraction(537,2560)),
        ("original 45-edge simplex test", repeated, Fraction(310976,32768*45)),
    ]
    for name, original, expected in early:
        groups = list(components(original))
        assert len(groups) == 1
        value = pin_mean(groups[0][1], record)
        assert value == expected
        proportions.append(value)
        print(f"{name}: {value}")
    for path in ARCHIVE:
        values = []
        for root, edges in components(read_edges(path)):
            value = pin_mean(edges,record)
            values.append(f"{len(edges)} edges: {value}")
            proportions.append(value)
            if path == OLD/"parity_edges.txt" and root == 56:
                assert edges == target
        print(path.parent.name, ", ".join(values))
    assert max(proportions) == Fraction(1525,7168) == pin_mean(target,record)

def audit_kernel(previous, modules, build, lean, env):
    previous(modules, build, lean, env)
    declarations = ["basis_columns", "representative_moments", "sixteen_translates"]
    query = build / "ComponentKernelAxioms.lean"
    query.write_text("import component_kernel\n" +
                     "".join(f"#print axioms ComponentPinKernel.{n}\n" for n in declarations))
    result = subprocess.run([lean,str(query)], cwd=build, env=env, text=True,
                            capture_output=True, check=True).stdout
    assert all(f"ComponentPinKernel.{n}'" in result for n in declarations)
    assert "Lean.ofReduceBool" not in result and "sorryAx" not in result
    print("All three representative-certificate theorems are kernel-checked.")


def main():
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    shared = load("component_shared", BASE / "verify_record.py")
    check_history(shared)
    pins = shared.check_graph(HERE, "component_graph.lean", "pin_witnesses.txt")
    assert pins == Fraction(1525,7168)
    wheel = load("component_wheel", BASE / "verify_wheel.py")
    binary, _ = wheel.verify(BASE/"expansion_certificate.txt", pins)
    old = Fraction(696997416973,699924480000)
    assert binary == Fraction(21781137407,21872640000) < old
    print(f"Binary ceiling {binary} ({100*float(binary):.11f}%).",flush=True)
    audit = load("component_previous", UPPER/"362447675-364019712-three-values"/"verify_record.py")
    shared.verify_lean(audit=lambda *args: audit_kernel(audit.audit_axioms, *args),
                       graph=HERE/"component_graph.lean",
                       binary_arithmetic=HERE/"component_binary.lean",
                       extra_modules=[HERE/"component_kernel.lean"])


if __name__ == "__main__":
    main()
