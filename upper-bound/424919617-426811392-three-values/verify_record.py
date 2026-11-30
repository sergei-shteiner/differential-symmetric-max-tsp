"""Verify the switched 252-contact graph at period-seven expansion 155/96."""

import argparse
from fractions import Fraction
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
UPPER = HERE.parent
GRAPH = UPPER / '2904126271-2916352000-two-values'
PREVIOUS = UPPER / '1912139129-1920651264-three-values'
MIXED = UPPER / '85145831-85524480-mixed-ports-three-values'
RATIO = Fraction(155, 96)


def load(name, path):
    spec = spec_from_file_location(name, path)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def check_circles():
    subprocess.run([sys.executable, '-B', str(PREVIOUS/'verify_record.py'), '--circles-only'], check=True)


def check_graph_and_tours():
    graph = load('switched_graph_support', GRAPH/'verify_record.py')
    pins_per_contact = graph.check_graph()
    mass = pins_per_contact * 252 * 32768
    assert mass == 1757520
    budget = 252 * (9*RATIO.numerator + 63*RATIO.denominator)
    ceiling = 1 - RATIO.numerator*mass/(32768*budget)
    support = load('switched_ternary_support', UPPER/'14520871599-14581760000-two-values'/'verify_record.py')
    audit = load('switched_ternary_audit', UPPER/'362447675-364019712-three-values'/'verify_record.py')
    audit.compare(HERE, 'switched_ternary.lean', ceiling, Fraction(1912139129,1920651264), support)
    device = load('switched_ternary_devices', UPPER/'11175373-11225088-three-values'/'verify_record.py')
    device.check_absolute_degrees(device.check_contact.main())
    physical = load('switched_ternary_cities', UPPER/'1005782429-1010257920-three-values'/'check_physical.py')
    physical.check_physical_block(GRAPH/'parity_edges.txt', part_size=84,
                                  rail_price=RATIO.denominator, signal_price=RATIO.numerator)
    modules = [UPPER/'1621736621-1628741632-three-values'/'uniform_selector.lean',
               UPPER/'696997416973-699924480000-two-values'/'doubled_graph.lean',
               MIXED/'contact_core.lean', MIXED/'mixed_bound.lean', MIXED/'wiring_budget.lean',
               UPPER/'1048942039-1053609984-three-values'/'parametric_mixed.lean', HERE/'switched_ternary.lean']
    names = [('parametric_mixed', 'ParametricMixed.'+theorem) for theorem in ('inventory_budget','tour_no_bound')]
    names.extend(('switched_ternary', 'SwitchedTernaryBound.'+theorem)
                 for theorem in ('budget','ceiling','no_case','strict_improvement','positive_gap'))
    graph.check_lean(modules, names)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--circles-only', action='store_true', help='check only the archived expansion certificate')
    args = parser.parse_args()
    check_circles()
    if not args.circles_only:
        check_graph_and_tours()
