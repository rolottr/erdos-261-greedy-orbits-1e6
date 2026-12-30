"""Finite tests of the arithmetic return and coloring lemmas for Erdős 261(iii)."""
import hashlib
import itertools
import json
import math
from pathlib import Path
import subprocess
import sys
from fractions import Fraction


STARTS, GAP, ODD, PREFIX = 20, 12, 15, 16


def require(ok, label):
    if not ok:
        print("VIOLATION:", label, file=sys.stderr)
        raise SystemExit(10)


def weight(j, d):
    return j*d - sum((d >> i) << i for i in range(1, d.bit_length()))


def edge(k, j, p, q, d):
    return (0 < d < 1 << (j-k) and d % 2 == 1 and
            q*weight(j, d) == p*((1 << (j-k))-1))


def examples(fault=None):
    cases = [(1, 3, 1, 1, 1), (6, 10, 2, 3, 1), (6, 12, 4, 3, 9),
             (1, 5, 1, 3, 1), (1, 5, 5, 3, 7), (5, 9, 5, 3, 3),
             (1, 9, 1, 3, 13)]
    if fault == "wrong-slope":
        cases[1] = (6, 10, 4, 3, 1)
    if fault == "wrong-splice":
        cases[-1] = (1, 9, 1, 3, 19)
    for row in cases:
        require(edge(*row), f"{fault or 'reference'} {row}")
    require(not any(edge(6, 10, 4, 3, d) for d in range(1, 16, 2)), "color conflation")
    require(not any(edge(6, 12, 2, 3, d) for d in range(1, 64, 2)), "color conflation")


def table():
    rows = []
    for k in range(1, STARTS+1):
        for t in range(1, GAP+1):
            j = k+t
            for d in range(1, 1 << t, 2):
                value = weight(j, d)
                if value >= 2*((1 << t)-1):
                    continue
                a = Fraction(value, (1 << t)-1)
                p, q = a.numerator, a.denominator
                if q > ODD:
                    continue
                require(edge(k, j, p, q, d), "slope equality")
                require(j % 2 == p % 2 and pow(2, t, q) == 1 % q, "phase")
                if p % 2 and t >= 2:
                    require((j*q+p) % 4 == 0, "odd phase")
                rows.append([k, j, p, q, d])
    return sorted(rows)


def compose(rows):
    total = 0
    for k, j, p, q, d in rows:
        for i, h, r, s, e in rows:
            if j != i or q != s or r not in (p, 2*q-p):
                continue
            for sign in (-1, 1):
                if r-q == sign*(p-q):
                    require(edge(k, h, p, q, (d << (h-j))+sign*e), "splicing")
                    total += 1
    require(total > 0, "no splices tested")
    return total


def merged_edges(k, p, q, length):
    states = {p}
    for j in range(k+1, k+length+1):
        require(len(states) <= j+2, "state count")
        require(len({r % q for r in states}) == 1, "common phase")
        if (p+j*q) % 2 == 0 and (p+j*q)//2 in states:
            yield (k, j, p, q)
        states = {child for r in states for child in (2*r, 2*r-j*q)
                  if 0 <= child <= (j+2)*q}


def verify_merged(rows):
    observed = {item for q in range(1, ODD+1, 2) for p in range(1, 2*q)
                if math.gcd(p, q) == 1 for k in range(1, STARTS+1)
                for item in merged_edges(k, p, q, GAP)}
    require(observed == {tuple(row[:4]) for row in rows}, "merged edge mismatch")
    for t in (4, 8, 16, 32, 64):
        k = (1 << t)-1-t
        require(edge(k, k+t, 1, 1, 1), "dyadic test point")
        require((k, k+t, 1, 1) in set(merged_edges(k, 1, 1, t)), "large start")
        require(not edge(k+1, k+t+1, 1, 1, 1), "shifted start")


def coloring_test():
    # All pairs of directed relations on four ordered vertices, edges forward only.
    pairs = list(itertools.combinations(range(4), 2))
    valid = 0
    for labels in itertools.product(range(4), repeat=len(pairs)):
        edges = dict(zip(pairs, labels))
        if any(edges[j, h] and edges[k, j] & ~edges[k, h]
               for k, j, h in itertools.combinations(range(4), 3)):
            continue
        valid += 1
        left = set(range(4))
        rank, color = {}, {}
        while left:
            before = left.copy()
            for k in before:
                for c in (1, 2):
                    if not any(j > k and edges[k, j] & c for j in before):
                        rank[k], color[k] = -len(before), c
                        left.remove(k)
                        break
            require(left != before, "finite peeling stalled")
        for (k, j), mask in edges.items():
            if mask & color[k]:
                require(rank[j] < rank[k], "rank descent")
        for choice in itertools.product((1, 2), repeat=4):
            path = [0]
            for j in range(1, 4):
                if edges[path[-1], j] & choice[path[-1]]:
                    path.append(j)
            require(all(edges[i, j] & choice[i] for i, j in itertools.combinations(path, 2)),
                    "clique extraction")
    return valid


def mesh():
    for k in range(1, PREFIX+1):
        sums = {0}
        for i in range(1, k):
            sums |= {s+(i << (k-i)) for s in sums}
        for p, q in ((1, 1), (1, 3), (2, 3), (5, 3), (14, 15)):
            points = sorted(q*(k+s)+p for s in sums)
            require(all(math.gcd(a, q) == 1 for a in points), "odd denominator")
            reach = q*(2*k+2)
            require(points[0] <= reach and (q << (k+1))-points[-1] <= reach, "endpoints")
            require(all(b-a <= 2*reach for a, b in zip(points, points[1:])), "cover")
            require(len(points)*(2*k+2) >= 1 << k, "cover count")


def main():
    if "--plant" in sys.argv:
        examples(sys.argv[-1])
        return
    if "--self-test" in sys.argv:
        for name in ("wrong-slope", "wrong-splice"):
            run = subprocess.run([sys.executable, __file__, "--plant", name],
                                 capture_output=True, text=True)
            require(run.returncode == 10 and "VIOLATION: "+name in run.stderr, "fault missed")
            print(run.stderr.strip())
        examples()
        print("CONTROL_OK")
        return
    examples()
    rows = table()
    if "--table" in sys.argv:
        print(json.dumps(rows))
        return
    constants = dict(starts=STARTS, gap=GAP, odd=ODD, prefix=PREFIX,
                     rows=len(rows), splices=compose(rows), graphs=coloring_test())
    verify_merged(rows)
    mesh()
    print(json.dumps(constants, sort_keys=True))
    print("sample slopes 2/3 = %.6f and 4/3 = %.6f" % (2/3, 4/3))
    if "--emit" in sys.argv:
        src = Path(__file__)
        meta = dict(script=src.name, script_sha256=hashlib.sha256(src.read_bytes()).hexdigest(),
                    constants=constants)
        src.with_name("constants.json").write_text(json.dumps(meta, indent=2, sort_keys=True)+"\n")
    print("PASS")


if __name__ == "__main__":
    main()
