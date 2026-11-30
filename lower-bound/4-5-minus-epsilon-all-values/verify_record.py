"""Run the finite checks and audit the public Lean theorems of this record."""

import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

RECORD = Path(__file__).resolve().parent
REPO = RECORD.parent.parent


def main():
    lean = os.environ.get('LEAN') or shutil.which('lean') or Path.home() / '.elan/bin/lean'
    version = subprocess.check_output([lean, '--version'], cwd=REPO, text=True)
    required = (REPO / 'lean-toolchain').read_text().strip().split(':v')[-1]
    if f'version {required},' not in version and f'version {required} ' not in version:
        raise RuntimeError(f'expected Lean {required}, got {version.strip()}')
    print(version.strip(), flush=True)
    theorem_count = 0
    for filename in ('centering.lean', 'layer_variance.lean', 'transfer.lean'):
        src = (RECORD / filename).read_text()
        declared = set(re.findall(r'^theorem (\w+)\b', src, re.M))
        expected = set(re.findall(r'^#print axioms ([\w.]+)$', src, re.M))
        if not declared or declared != {name.split('.')[-1] for name in expected}:
            raise AssertionError(f'missing public theorem dependency report in {filename}')
        run = subprocess.run([lean, '--trust=0', str(RECORD / filename)], cwd=REPO,
                             capture_output=True, text=True, check=False)
        print(run.stdout, end='', flush=True)
        if run.stderr:
            print(run.stderr, end='', file=sys.stderr)
        run.check_returncode()
        reports = dict(re.findall(r"'([\w.]+)' depends on axioms: \[([^\]]*)\]", run.stdout))
        free = set(re.findall(r"'([\w.]+)' does not depend on any axioms", run.stdout))
        if set(reports) | free != expected:
            raise AssertionError(f'unexpected dependency report in {filename}')
        for name, dependencies in reports.items():
            unexpected = set(dependencies.split(', ')) - {'propext', 'Quot.sound', 'Classical.choice'}
            if unexpected:
                raise AssertionError(f'{name} uses {unexpected}')
        theorem_count += len(expected)
    for script in ('check_centering.py', 'check_layers.py'):
        subprocess.run([sys.executable, '-B', str(RECORD / script)], cwd=REPO, check=True)
    print(f'{theorem_count} public Lean dependency reports checked', flush=True)


if __name__ == '__main__':
    main()
