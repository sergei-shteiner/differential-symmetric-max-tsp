"""Verify the 252-contact mixed-port bound on prices 0,101,163."""
import argparse
from fractions import Fraction
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

HERE = Path(__file__).resolve().parent
UPPER = HERE.parent
BINARY = UPPER / "8494602451-8530329600-two-values"
PREVIOUS = UPPER / "1005782429-1010257920-three-values"
MIXED = UPPER / "85145831-85524480-mixed-ports-three-values"
PERIOD_SEVEN = UPPER / "87177447-87556096-three-values"


def load(name, path):
    spec = spec_from_file_location(name, path)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--physical-only", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled.")
    physical = load("cross_tour_checks", PREVIOUS / "check_physical.py")
    physical.check_physical_block(BINARY / "parity_edges.txt", part_size=84)
    if args.physical_only:
        return
    shared = load("cross_proof_checks", UPPER / "362447675-364019712-three-values" / "verify_record.py")
    graph = shared.load("cross_witness_tests", shared.BASE / "verify_record.py")
    cross = load("cross_graph_checks", BINARY / "verify_binary.py")
    pins = cross.check_graph()
    wheel = shared.load("cross_wheel", shared.BASE / "verify_wheel.py")
    windows = shared.load("cross_windows", shared.CIRCLES / "verify_expansion.py")
    coarse = shared.load("cross_range_check", UPPER / "679671907-682622976-three-values" / "verify_circles.py")
    refined = shared.load("cross_refined_check", PERIOD_SEVEN / "verify_circles.py")
    expansion = refined.check(shared.CIRCLES / "expansion_low.txt",
                              PERIOD_SEVEN / "circle_refinements.txt", coarse, windows, wheel)
    assert expansion == Fraction(163, 101)
    cost = 1 - pins / (9 + 63/expansion)
    shared.compare(HERE, "cross_mixed.lean", cost, Fraction(1005782429, 1010257920), graph)
    contact = shared.load("cross_local_contacts", UPPER / "11175373-11225088-three-values" / "verify_record.py")
    contact.check_absolute_degrees(contact.check_contact.main())
    extras = [UPPER / "1621736621-1628741632-three-values" / "uniform_selector.lean",
              UPPER / "696997416973-699924480000-two-values" / "doubled_graph.lean",
              MIXED / "contact_core.lean", MIXED / "mixed_bound.lean",
              MIXED / "wiring_budget.lean", HERE / "cross_mixed.lean"]
    graph.verify_lean(extras, graph_dependencies=cross.GRAPH_MODULES, graph=BINARY / "cross_graph.lean",
                      binary_arithmetic=BINARY / "cross_binary.lean",
                      audit=lambda *args: cross.audit_kernel(shared.audit_axioms, *args))


if __name__ == "__main__":
    main()
