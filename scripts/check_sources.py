"""Check the tracked release inventory and compare the pinned upstream statements."""
from hashlib import sha256
from pathlib import Path
import re
import subprocess
from urllib.request import urlopen


def inventory():
    files = subprocess.check_output(["git", "ls-files", "-z"]).decode().split("\0")[:-1]
    forbidden = re.compile(
        r"bot[f]arm|mac[-]studio|\bmin[i]\b|/(?:Use[r]s|hom[e])/|"
        r"orca_session[_]id|\b(?:seat|dispatch|task|ctx)[_-][a-z0-9]{6,}", re.I
    )
    lines = []
    for name in sorted(files):
        content = Path(name).read_bytes()
        if forbidden.search(name) or forbidden.search(content.decode()):
            raise SystemExit(f"Privacy check failed for {name}")
        if name != "SHA256SUMS":
            lines.append(f"{sha256(content).hexdigest()}  {name}\n")
    if "".join(lines) != Path("SHA256SUMS").read_text():
        raise SystemExit("SHA256SUMS must cover every other tracked file exactly once")
    print(f"PASS release inventory and privacy scan ({len(files)} files)")


def alignment():
    pin = "55848f67a084981e85b54a1503255c90211d06b1"
    url = (f"https://raw.githubusercontent.com/google-deepmind/formal-conjectures/{pin}/"
           "FormalConjectures/ErdosProblems/261.lean")
    with urlopen(url, timeout=60) as response:
        raw = response.read()
    if sha256(raw).hexdigest() != "e9951c7e35e060b4c06ce74906ae560b2423a2c5762c4905fa5300d1c8583f82":
        raise SystemExit("Unexpected upstream source digest")
    source = raw.decode()
    local = Path("lean/Fold261.lean").read_text()
    definition = "def Erdos261InfiniteRepresentation "
    if source.count(definition) != 1 or local.count(definition) != 1:
        raise SystemExit("Expected one representation predicate per source")
    if source.split(definition)[1].split("\n\n")[0] != local.split(definition)[1].split("\n\n")[0]:
        raise SystemExit("Representation predicate differs from upstream")
    target = source.split("theorem erdos_261.parts.iii : ")[1].split(" :=")[0]
    conclusion = local.split("theorem reduction (hz : zeros.Infinite) : ")[1].split(" :=")[0]
    if conclusion != target:
        raise SystemExit("Conclusion of the conditional reduction differs from part (iii)")
    print(f"PASS exact representation predicate and conditional conclusion at {pin}")


if __name__ == "__main__":
    inventory()
    files = sorted(Path("lean").glob("*.lean"))
    if [p.stem for p in files] != ["Fold261", "Third"]:
        raise SystemExit("Update the build and replay list for changed modules")
    for path in files:
        if re.search(r"\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern)\b",
                     path.read_text()):
            raise SystemExit(f"Forbidden Lean construct in {path}")
    print("PASS Lean source scan")
    alignment()
