"""Enumerate states by scaled residuals for both original digits, without floor sums."""
import json
from math import gcd


def replay():
    result = []
    for q in range(1, 16, 2):
        for p in range(1, 2*q):
            if gcd(p, q) != 1:
                continue
            for k in range(1, 21):
                paths = [(p, 0)]
                for j in range(k+1, k+13):
                    successors = []
                    for r, word in paths:
                        for digit in (0, 1):
                            v = 2*r - digit*j*q
                            code = word*2+digit
                            if 0 < v < (j+2)*q:
                                successors.append((v, code))
                                if v == p and digit:
                                    result.append([k, j, p, q, code])
                    paths = successors
    return sorted(result)


if __name__ == "__main__":
    print(json.dumps(replay()))
