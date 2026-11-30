"""Reproduce the 336-contact binary ceiling and audit its Lean dependencies."""

from fractions import Fraction
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path


HERE = Path(__file__).resolve().parent
UPPER = HERE.parent
PREVIOUS = UPPER / "3915717511-3932160000-two-values"


def check_construction(base, target):
    """Rebuild the labelled graph from the 168-contact record, in file order."""
    original = [tuple(map(int, line.split())) for line in
                (base / "parity_edges.txt").read_text().splitlines()]
    basis = (6, 13, 10, 5)

    def relabel(c):
        result = 0
        for i, image in enumerate(basis):
            if c & (1 << i):
                result ^= image
        return result

    if len(original) != 168 or len({relabel(c) for c in range(16)}) != 16:
        raise ValueError("The expected base graph and bijective relabelling are required")
    edges = [list(e) for e in original]
    edges.extend([u+56, v+56, relabel(c)] for u, v, c in original)
    for a, b in ((83, 210), (217, 14), (295, 47)):
        if edges[a][2] != edges[b][2]:
            raise ValueError("Exchange of different labels")
        edges[a][1], edges[b][1] = edges[b][1], edges[a][1]
    expected = "".join(f"{u} {v} {c}\n" for u, v, c in edges)
    if (target / "parity_edges.txt").read_text() != expected:
        raise ValueError("The stored graph differs from the stated construction")


def main():
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled.")
    check_construction(PREVIOUS, HERE)
    earlier = UPPER / "362447675-364019712-three-values" / "verify_record.py"
    spec = spec_from_file_location("wheel_record", earlier)
    shared = module_from_spec(spec)
    spec.loader.exec_module(shared)
    record = shared.load("graph_record", shared.BASE / "verify_record.py")
    wheel = shared.load("wheel", shared.BASE / "verify_wheel.py")
    pins = record.check_graph(HERE, "doubled_graph.lean", "pin_witnesses.txt")
    binary, _ = wheel.verify(shared.BASE / "expansion_certificate.txt", pins)
    shared.compare(HERE, "doubled_binary.lean", binary,
                   Fraction(3915717511, 3932160000), record)
    record.verify_lean(audit=shared.audit_axioms, graph=HERE / "doubled_graph.lean",
                       binary_arithmetic=HERE / "doubled_binary.lean")


if __name__ == "__main__":
    main()
