"""Check a complete period-seven prefix record using the archived transfer runner."""
from fractions import Fraction
from functools import partial
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

HERE = Path(__file__).resolve().parent
UPPER = HERE.parent


def load(name, path):
    spec = spec_from_file_location(name, path)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def prices(path):
    catalogue, overrides = [], {}
    for line in path.read_text().splitlines():
        label, *values = line.split()
        if label == 'v':
            vector = tuple(map(Fraction, values))
            assert len(vector) == 7 and min(vector) > 0 and min(vector[2:4]) >= 1
            catalogue.append(vector)
        else:
            serial, bits = label.split(':')
            key = int(serial), bits
            index, = map(int, values)
            assert int(serial) >= 0 and set(bits) <= {'0','1'} and key not in overrides
            assert 0 <= index < len(catalogue)
            overrides[key] = catalogue[index]
    return overrides


def run(directory, expansion, previous, circles_only):
    checker = load('prefix_marked', UPPER/'135731273-136335360-three-values'/'verify_record.py')
    logarithms = load('prefix_logarithms', UPPER/'24408386541127-24517013520384-three-values'/'fixed_log.py')
    prefix = load('prefix_weights', HERE/'exposure.py')
    finite = load('prefix_finite_populations', HERE/'check_sampling.py')
    print(f'{finite.check_prefixes()} exact finite-population prefix checks.', flush=True)
    window_check = load('prefix_trace_checks', UPPER/'3047400877-3060965376-three-values'/'check_marked_windows.py')
    windows = load('prefix_marked_windows', checker.HERE/'verify_marked.py')
    window_check.check_windows(windows.marked_window)
    d,r = expansion.numerator, expansion.denominator
    test = partial(checker.check_circles, exposure=prefix.exact_exposure(logarithms.enclosed_log),
                   price_overrides=prices(directory/f'prices_{d}_{r}.txt'))
    transfer = load('prefix_tour_bound', UPPER/'1048942039-1053609984-three-values'/'verify_record.py')
    transfer.run(directory, expansion, previous, 'marked_bound.lean', f'MarkedBound{d}',
                 circles_only, circle_check=test)
