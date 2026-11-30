"""Reproduce the finite and formal checks with a pinned Lean compiler."""
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path


def main():
    directory = Path(__file__).resolve().parent
    subprocess.run([sys.executable,'-B',str(directory/'check.py')],check=True)
    env = dict(os.environ)
    env.setdefault('ELAN_TOOLCHAIN','leanprover/lean4:v4.14.0')
    lean = env.get('LEAN') or shutil.which('lean') or str(Path.home()/'.elan/bin/lean')
    version = subprocess.check_output([lean,'--version'],cwd=directory,env=env,text=True)
    if 'version 4.14.0,' not in version:
        raise SystemExit(f'Use Lean 4.14.0. Found {version.strip()}')
    result = subprocess.run([lean,'--trust=0','Cut.lean'],cwd=directory,env=env,
                            stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    print(result.stdout,end='')
    result.check_returncode()
    reports = re.findall(r"'SeparatedCut\.([^']+)' depends on axioms: \[(.*?)\]",result.stdout)
    assert {name for name,_ in reports} == {'grouped_comparator','separate_ends','normalized_count','transfer'}
    for _,axioms in reports:
        assert set(axioms.split(', ')) <= {'propext','Quot.sound','Classical.choice'}


if __name__=='__main__':
    main()
