"""Recompute the finite certificates in scratch space and test corrupted inputs."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def table(script, *args):
    return json.loads(subprocess.check_output([sys.executable, script, *args]))


def check(directory, *args):
    print(f"Gate 0 / {directory.name}", flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        script = Path(tmp) / "verify.py"
        shutil.copyfile(directory / script.name, script)
        subprocess.run([sys.executable, script, *args], cwd=tmp, check=True)
        if (Path(tmp) / "constants.json").read_bytes() != (directory / "constants.json").read_bytes():
            raise SystemExit(f"Certificate mismatch in {directory.name}")
        ref = directory / "reference.py"
        if ref.exists() and table(script, "--table") != table(ref):
            raise SystemExit(f"Reference mismatch in {directory.name}")
        subprocess.run([sys.executable, script, "--self-test"], check=True)


if __name__ == "__main__":
    root = Path(__file__).resolve().parent
    check(root / "fold", "--manifest")
    for group in ("returns", "layers", "graphs"):
        check(root / group, "--emit")
    check(root / "periods", "--emit-constants", "constants.json")
    for args in ([], ["--self-test"]):
        subprocess.run([sys.executable, root / "terminal_masks.py", *args], check=True)
