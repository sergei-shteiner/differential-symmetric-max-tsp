"""Replay the finite certificates for the lifted parity reduction."""

import os
from pathlib import Path
import subprocess
import sys
import tempfile


def main():
    here = Path(__file__).resolve().parent
    previous = here.parent / "7163-7188-paired-contacts"
    scripts = (
        previous / "transfer_rails.py",
        previous / "direct_contracted.py",
        previous / "direct_contracted_canonical.py",
        here / "vector_cycle.py",
        here / "check_predicate_cover.py",
        here / "vector_label_certificate.py",
        here / "check_labelled_words.py",
        here / "short_circle.py",
        here / "paired_flow.py",
        here / "rewired.py",
    )
    for script in scripts:
        print(f"Checking {script.name}", flush=True)
        subprocess.run([sys.executable, "-B", str(script)], check=True)
    with tempfile.TemporaryDirectory(prefix="tsp-lift-lean-") as build:
        env = dict(os.environ, LEAN_PATH=build)
        for module in (here.parent / "2449-2454-wheel" / "HybridRounding.lean",
                       previous / "transfer_rails.lean", here / "vector_decoder.lean", here / "vector_lift.lean",
                       here / "vector_damage.lean", here / "vector_label.lean",
                       here / "short_circle.lean", here / "paired_flow.lean", here / "rewired.lean"):
            subprocess.run(["lean", "-o", str(Path(build) / f"{module.stem}.olean"),
                            str(module)], cwd=module.parent, env=env, check=True)
            print(f"Lean checked {module.stem}", flush=True)


if __name__ == "__main__":
    main()
