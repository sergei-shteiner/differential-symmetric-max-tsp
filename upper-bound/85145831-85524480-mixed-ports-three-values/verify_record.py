"""Verify the mixed-port ceiling, the inherited graph and circles, and the new physical tests."""
from fractions import Fraction as F
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

import check_contact
import check_wiring
import gluing

HERE = Path(__file__).resolve().parent
UPPER = HERE.parent
BINARY = UPPER / "696997416973-699924480000-two-values"
LAST = UPPER / "87177447-87556096-three-values"
FOUR = UPPER / "679671907-682622976-three-values"
SHARED = UPPER / "362447675-364019712-three-values"


def main():
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    check_contact.main()
    gluing.main()
    assert check_wiring.test_base_graph(BINARY / "parity_edges.txt") == 672
    check_wiring.main()
    spec = spec_from_file_location("shared_verifier", SHARED / "verify_record.py")
    shared = module_from_spec(spec)
    spec.loader.exec_module(shared)
    wheel = shared.load("wheel_kernel", shared.BASE / "verify_wheel.py")
    period = shared.load("period_seven", shared.CIRCLES / "verify_expansion.py")
    coarse = shared.load("four_ranges", FOUR / "verify_circles.py")
    refined = shared.load("refined_circles", LAST / "verify_circles.py")
    expansion = refined.check(shared.CIRCLES / "expansion_low.txt", LAST / "circle_refinements.txt",
                              coarse, period, wheel)
    binary_source = shared.load("doubled_construction", BINARY / "verify_binary.py")
    binary_source.check_construction(binary_source.PREVIOUS, BINARY)
    record = shared.load("graph_verifier", shared.BASE / "verify_record.py")
    pins = record.check_graph(BINARY, "doubled_graph.lean", "pin_witnesses.txt")
    assert pins == F(6969, 32768) and expansion == F(163, 101)
    bound = 1 - pins / (9 + 63/expansion)
    shared.compare(HERE, "mixed_bound.lean", bound, F(87177447,87556096), record)
    selector = UPPER / "1621736621-1628741632-three-values" / "uniform_selector.lean"
    modules = [selector, shared.CIRCLES / "joint_flips.lean", LAST / "refined_ternary.lean",
               HERE / "contact_core.lean", HERE / "mixed_bound.lean", HERE / "wiring_budget.lean"]
    record.verify_lean(modules, audit=shared.audit_axioms, graph=BINARY / "doubled_graph.lean",
                       binary_arithmetic=BINARY / "doubled_binary.lean")


if __name__ == "__main__":
    main()
