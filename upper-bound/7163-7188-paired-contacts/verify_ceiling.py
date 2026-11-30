"""Rebuild the certificates used by the independent three-price hardness bound."""

import os
from pathlib import Path
import subprocess
import sys
import tempfile


def main():
    source = Path(__file__).resolve().parent
    for name in ("transfer_rails", "transfer_weighted", "direct_contracted",
                 "transfer_split_medium", "direct_contracted_obstruction"):
        subprocess.run([sys.executable, "-B", str(source / f"{name}.py")], check=True)
    with tempfile.TemporaryDirectory(prefix="tsp-ceiling-lean-") as build:
        env = dict(os.environ, LEAN_PATH=build)
        modules = [source.parent / "2449-2454-wheel" / "HybridRounding.lean"]
        modules.extend(source / f"{name}.lean" for name in (
            "transfer_rails", "transfer_weighted", "transfer_accounting",
            "transfer_split_medium", "direct_contracted_obstruction"))
        for module in modules:
            subprocess.run(["lean", "-o", str(Path(build) / f"{module.stem}.olean"),
                            module.name], cwd=module.parent, env=env, check=True)
            print(f"Lean checked {module.stem}", flush=True)


if __name__ == "__main__":
    main()
