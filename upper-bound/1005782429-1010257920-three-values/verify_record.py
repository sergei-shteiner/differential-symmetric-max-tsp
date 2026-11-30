"""Check the 126-contact mixed-port reduction and rebuild its Lean proof."""
from fractions import Fraction
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
UPPER = HERE.parent
BINARY = UPPER / "130686684449-131235840000-two-values"
PREVIOUS = UPPER / "11175373-11225088-three-values"
MIXED = UPPER / "85145831-85524480-mixed-ports-three-values"


def load_shared():
    source = UPPER / "362447675-364019712-three-values" / "verify_record.py"
    spec = spec_from_file_location("merged_verification_helpers", source)
    shared = module_from_spec(spec)
    spec.loader.exec_module(shared)
    return shared


def main():
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    shared = load_shared()
    graph = shared.load("merged_graph_verifier", shared.BASE / "verify_record.py")
    binary = shared.load("merged_binary_verifier", BINARY / "verify_binary.py")
    pins = binary.check_graph()

    wheel = shared.load("merged_wheel", shared.BASE / "verify_wheel.py")
    period = shared.load("merged_period", shared.CIRCLES / "verify_expansion.py")
    previous_circles = UPPER / "679671907-682622976-three-values"
    coarse = shared.load("merged_coarse", previous_circles / "verify_circles.py")
    final_circles = UPPER / "87177447-87556096-three-values"
    refined = shared.load("merged_refined", final_circles / "verify_circles.py")
    expansion = refined.check(shared.CIRCLES / "expansion_low.txt",
                              final_circles / "circle_refinements.txt", coarse, period, wheel)
    assert expansion == Fraction(163, 101)
    ceiling = 1 - pins / (9 + 63/expansion)
    shared.compare(HERE, "merged_mixed.lean", ceiling, Fraction(11175373, 11225088), graph)

    previous = shared.load("merged_contact_tests", PREVIOUS / "verify_record.py")
    previous.check_absolute_degrees(previous.check_contact.main())

    modules = [UPPER / "1621736621-1628741632-three-values" / "uniform_selector.lean",
               UPPER / "696997416973-699924480000-two-values" / "doubled_graph.lean",
               MIXED / "contact_core.lean", MIXED / "mixed_bound.lean",
               MIXED / "wiring_budget.lean", HERE / "merged_mixed.lean"]
    graph.verify_lean(modules, graph_dependencies=binary.GRAPH_MODULES, graph=BINARY / "merged_graph.lean",
                      binary_arithmetic=BINARY / "merged_binary.lean",
                      audit=lambda *args: binary.audit_kernel(shared.audit_axioms, *args))
    subprocess.run([sys.executable, "-B", str(HERE / "check_physical.py")], check=True)


if __name__ == "__main__":
    main()
