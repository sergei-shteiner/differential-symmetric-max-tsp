"""Check the coupled circle estimate and its transfer to the 252-contact Max-TSP instance."""
import argparse
from fractions import Fraction
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
UPPER = HERE.parent
CROSS = UPPER / "8494602451-8530329600-two-values"
MIXED = UPPER / "85145831-85524480-mixed-ports-three-values"
REFINED = UPPER / "87177447-87556096-three-values"


def load(name, path):
    spec = spec_from_file_location(name, path)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def check_circles(shared, directory, expansion):
    wheel = load("coupled_wheel", shared.BASE / "verify_wheel.py")
    windows = load("coupled_windows", shared.CIRCLES / "verify_expansion.py")
    four = load("coupled_four_ranges", UPPER / "679671907-682622976-three-values" / "verify_circles.py")
    refined = load("coupled_refinements", REFINED / "verify_circles.py")
    checker = load("coupled_certifier", HERE / "verify_coupled.py")
    checker.check(shared.CIRCLES / "expansion_low.txt", REFINED / "circle_refinements.txt",
                  directory / "circle_witnesses.txt", expansion, four, windows, wheel, refined)

def run(directory, expansion, previous, proof_file, namespace, circles_only=False, *, circle_check=check_circles):
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    shared = load("coupled_support", UPPER / "362447675-364019712-three-values" / "verify_record.py")
    circle_check(shared, directory, expansion)
    if circles_only:
        return

    record = load("coupled_lean_builder", shared.BASE / "verify_record.py")
    graph = load("coupled_cross_graph", CROSS / "verify_binary.py")
    pins = graph.check_graph()
    ceiling = 1 - pins/(9 + 63/expansion)
    shared.compare(directory, proof_file, ceiling, previous, record)
    device = load("coupled_contact_checks", UPPER / "11175373-11225088-three-values" / "verify_record.py")
    device.check_absolute_degrees(device.check_contact.main())
    test = load("coupled_cities", UPPER / "1005782429-1010257920-three-values" / "check_physical.py")
    test.check_physical_block(CROSS / "parity_edges.txt", part_size=84,
                              rail_price=expansion.denominator, signal_price=expansion.numerator)

    def audit(modules, build, lean, env):
        graph.audit_kernel(shared.audit_axioms, modules, build, lean, env)
        names = ["ParametricMixed.inventory_budget", "ParametricMixed.tour_no_bound",
                 namespace+".budget", namespace+".ceiling", namespace+".no_case",
                 namespace+".strict_improvement", namespace+".positive_gap"]
        query = build / "CoupledTransferAxioms.lean"
        query.write_text(f"import {Path(proof_file).stem}\n" + "".join(f"#print axioms {n}\n" for n in names))
        report = subprocess.run([lean, "--trust=0", str(query)], cwd=build, env=env, check=True,
                                capture_output=True, text=True).stdout
        assert all(f"'{n}'" in report for n in names)
        assert "sorryAx" not in report and "Lean.ofReduceBool" not in report
        print("Kernel checked the parametric every-tour transfer and this price specialization.")

    modules = [UPPER / "1621736621-1628741632-three-values" / "uniform_selector.lean",
               UPPER / "696997416973-699924480000-two-values" / "doubled_graph.lean",
               MIXED / "contact_core.lean", MIXED / "mixed_bound.lean", MIXED / "wiring_budget.lean",
               HERE / "parametric_mixed.lean", directory / proof_file]
    record.verify_lean(modules, graph_dependencies=graph.GRAPH_MODULES, graph=CROSS / "cross_graph.lean",
                       binary_arithmetic=CROSS / "cross_binary.lean", audit=audit)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--circles-only", action="store_true")
    run(HERE, Fraction(255,158), Fraction(2011564369,2020515840), "coupled_bound.lean",
        "CoupledCircleBound", parser.parse_args().circles_only)
