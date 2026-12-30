"""Audit all named declarations in the two Lean sources, after kernel replay."""
import json
from pathlib import Path
import re
import subprocess


def declarations(path):
    stack = []
    for line in path.read_text().splitlines():
        if line.startswith("namespace "):
            stack.append(line.split()[1])
        elif line.startswith("end "):
            if stack.pop() != line.split()[1]:
                raise SystemExit(f"Unmatched namespace in {path}")
        elif m := re.match(r"^(?:noncomputable )?(theorem|lemma|def|abbrev) (\w+)\b", line):
            yield ".".join([*stack, m[2]]), m[1]
        elif line and not line.startswith((" ", "import ", "open ", "variable ", "set_option ",
                                           "noncomputable section", "end")):
            raise SystemExit(f"Unrecognized top-level command in {path}: {line}")
    if stack:
        raise SystemExit(f"Unclosed namespace in {path}")


def audit():
    for dep in json.loads(Path("lake-manifest.json").read_text())["packages"]:
        path = Path(".lake/packages") / dep["name"]
        rev = subprocess.check_output(["git", "-C", path, "rev-parse", "HEAD"], text=True).strip()
        if rev != dep["rev"]:
            raise SystemExit(f"Wrong revision of {path}")
    names = dict(pair for src in sorted(Path(".").glob("*.lean")) for pair in declarations(src))
    commands = "import Third\n" + "".join(
        f"#print axioms {name}\n" for name in names
    )
    result = subprocess.run(["lake", "env", "lean", "--stdin"], input=commands,
                            stdout=subprocess.PIPE, text=True)
    print(result.stdout, end="")
    result.check_returncode()
    rows = result.stdout.splitlines()
    if not names or len(rows) != len(names):
        raise SystemExit("Incomplete declaration audit")
    for name, row in zip(names, rows):
        if row == f"'{name}' does not depend on any axioms":
            continue
        match = re.fullmatch(r"'([^']+)' depends on axioms: \[(.+)\]", row)
        if not match or match[1] != name or not set(match[2].split(", ")) <= {
            "propext", "Classical.choice", "Quot.sound"
        }:
            raise SystemExit(f"Unexpected dependencies or output for {name}: {row}")
    proofs = sum(k in ("theorem", "lemma") for k in names.values())
    print(f"PASS {len(names)} declarations including {proofs} theorems and lemmas")


if __name__ == "__main__":
    audit()
