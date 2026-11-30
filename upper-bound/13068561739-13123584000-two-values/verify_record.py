"""Verify the doubled and spliced parity graph, binary expansion and conditional tour bound."""
import argparse
from fractions import Fraction
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
UPPER = HERE.parent
BASE = UPPER / "14520871599-14581760000-two-values"
OLD_GRAPH = UPPER / "2904126271-2916352000-two-values"
CIRCLE = UPPER / "13068573703-13123584000-two-values"
CIRCLE_CHECKER = UPPER / "580826189-583270400-two-values"
POST_SPLICE_SWITCHES = ((392, 166), (372, 115), (358, 83), (248, 38), (252, 209), (382, 157), (420, 175), (455, 199), (502, 45))
GRAPH_MODULES = (
    HERE / "cross_kernel.lean",
    HERE / "CrossWordMass.lean",
    HERE / "CrossWordStripes.lean",
    HERE / "CrossWordWitness.lean",
)


def load(name, path):
    spec = spec_from_file_location(name, path)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def check_graph():
    shared = load("switched_graph_support", BASE / "verify_record.py")
    def read(path):
        return [tuple(map(int, row.split())) for row in path.read_text().splitlines()]

    base = read(OLD_GRAPH / "parity_edges.txt")
    basis = (10, 15, 12, 4)
    relabel = []
    for c in range(16):
        value = 0
        for bit, image in enumerate(basis):
            if c & (1 << bit):
                value ^= image
        relabel.append(value)
    assert sorted(relabel) == list(range(16))
    first = base.copy()
    second = [(84+u, 84+v, relabel[c]) for u, v, c in base]
    u, v, c = first[11]
    x, y, d = second[199]
    assert c == d
    first[11], second[199] = (u, y, c), (x, v, d)
    edges = first + second
    for i, j in POST_SPLICE_SWITCHES:
        u, v, label = edges[i]
        x, y, other = edges[j]
        assert label == other
        edges[i], edges[j] = (u, y, label), (x, v, other)
    assert edges == read(HERE / "parity_edges.txt")
    adj = [set() for _ in range(336)]
    for u, v, _ in edges:
        adj[u].add(168+v)
        adj[168+v].add(u)
    assert all(len(nbs) == 3 for nbs in adj)
    reached, queue = {0}, [0]
    for u in queue:
        for v in adj[u] - reached:
            reached.add(v)
            queue.append(v)
    assert len(reached) == 336
    result = shared.check_graph(HERE, "cross_graph.lean", "pin_witnesses.txt")
    witnesses = read(HERE / "pin_witnesses.txt")
    assert len(witnesses) == 2048 and sum(chosen.bit_count() for _, chosen in witnesses) == 219716
    assert result == Fraction(7847, 36864)
    return result


def check_lean(extra_modules=(), extra_audit=()):
    """Build fresh graph, word witnesses, binary theorem and optional further modules."""
    shared = load("switched_build", BASE / "verify_record.py")
    review = load("switched_review", UPPER / "362447675-364019712-three-values" / "verify_record.py")
    critical = [
        ("cross_graph", "CrossParityCertificate.graph_valid"),
        ("cross_graph", "CrossParityCertificate.hubRows_actual"),
        *(("cross_kernel", "CrossPinKernel."+name) for name in
          ("compatible", "independent", "pin_moment", "odd_moment", "per_word_cap",
           "lane_bound", "digit_mass_mod", "digit_mass_exact")),
        ("CrossWordMass", "CrossPackedWordMass.bit_moments"),
        ("CrossWordMass", "CrossPackedWordMass.per_word_bit_cap"),
        *(("CrossWordStripes", "CrossWordStripes."+name) for name in
          ("hub_odd", "selected_is_odd", "no_selected_edge")),
        ("CrossWordWitness", "CrossWordWitness.wordwise_witness"),
        *(("switched_binary", "SwitchedBinaryBound."+name) for name in
          ("ceiling", "strict_improvement", "no_case")),
        *extra_audit,
    ]

    def audit(modules, build, lean, env):
        review.audit_axioms(modules, build, lean, env)
        query = build / "SwitchedAxioms.lean"
        imports = sorted({mod for mod, _ in critical})
        query.write_text("".join(f"import {mod}\n" for mod in imports) +
                         "".join(f"#print axioms {name}\n" for _, name in critical))
        report = subprocess.run([lean, str(query)], cwd=build, env=env, check=True,
                                capture_output=True, text=True).stdout
        assert all(f"'{name}'" in report for _, name in critical)
        assert "Lean.ofReduceBool" not in report and "sorryAx" not in report
        print(f"Kernel-only dependency audit passed for {len(critical)} key declarations.", flush=True)

    shared.verify_lean(extra_modules, audit, graph_dependencies=GRAPH_MODULES,
                       graph=HERE / "cross_graph.lean", binary_arithmetic=HERE / "switched_binary.lean")


def check_binary(pins):
    shared = load("switched_fraction_support", BASE / "verify_record.py")
    review = load("switched_comparison", UPPER / "362447675-364019712-three-values" / "verify_record.py")
    lam = Fraction(1003, 1000)
    circle = load("switched_circle", CIRCLE_CHECKER / "verify_record.py")
    circle.check_circle(CIRCLE, lam)
    ceiling = 1 - (pins + (Fraction(1, 3) - pins)*(lam-1)) / (16*(1+Fraction(61, 28)))
    review.compare(HERE, "switched_binary.lean", ceiling, Fraction(2904126271, 2916352000), shared)
    return ceiling


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--graph-only", action="store_true", help="run only the graph and matching checks")
    args = parser.parse_args()
    p = check_graph()
    if not args.graph_only:
        check_binary(p)
        check_lean()
