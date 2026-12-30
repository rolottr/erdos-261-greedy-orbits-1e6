"""Finite tests of the dyadic reduction, periodic obstruction and forced orbit."""
from hashlib import sha256
from itertools import product
from pathlib import Path
import json
import subprocess
import sys


def need(ok, reason):
    if not ok:
        print("VIOLATION: " + reason, file=sys.stderr)
        raise SystemExit(10)


def next_states(n, r, q):
    return [s for s in (2*r, 2*r-q*n) if 0 < s < q*(n+2)]


def forced(a):
    return (3*a+8) if a % 2 == 0 else (6*a+10)


def verify_forced(a, r):
    need(0 < r < 9*(a+2) and r % 9 != 0, "domain")
    need(next_states(a+1, r, 9) == [forced(a+1)], "q9 forced tail")


def verify_return(n):
    z = 0
    for k in range(1, n+1):
        z = abs(2*z-k)
    need(z == 0, f"not balanced at {n}")


def orbit(limit):
    z, zeros = 0, [0]
    for k in range(1, limit+1):
        z = abs(2*z-k)
        need(z <= k, "folded bound")
        if z == 0:
            need(k % 4 == 2, "return residue")
            zeros.append(k)
    return zeros


def verify_choices(zeros):
    paths = set()
    for choices in product((0, 1), repeat=len(zeros)-1):
        plan = dict(zip(zeros, choices))
        prefix = z = mask = 0
        for n in range(1, zeros[-1]+1):
            take = plan[n-1] if z == 0 else int(z > 0)
            mask = 2*mask+take
            prefix = 2*prefix+n*take
            z = 2*z+n*(1-2*take)
            need(abs(z) <= n, "strict interior")
            need(2*((1 << n)-prefix) == n+2+z, "prefix identity")
            need((z == 0) == (n in zeros), "folded agreement")
        paths.add(mask)
    need(len(paths) == 1 << (len(zeros)-1), "choice count")
    return len(paths)


def verify_periodic(period):
    cutoff = (2 << period)-period
    for n in (cutoff, cutoff+1, cutoff+2, 10**6, 10**12):
        # Repeat at n+period removes a whole term from the opposing tail.
        cap = ((n+2) << period) - (n+period)
        need((cap < n << period) == (n > cutoff), "periodic cutoff")
    for p in product((-1, 0, 1), repeat=period):
        slope = (1 << period)+sum(x << i for i, x in enumerate(p))
        need(slope > 0, "binary slope")
    m = period
    n = (2 << m)-m-2
    need(sum((n+i) << (m-i) for i in range(1, m+1)) == n << m, "block")


def prefix_partitions():
    for length in range(1, 16):
        z = orbit(length)
        masks = set()
        for bits in product((0, 1), repeat=length):
            t = sum((i+1)*b << (length-1-i) for i, b in enumerate(bits))
            if 2*t == (2 << length)-length-2:
                masks.add(bits)
        need(bool(masks) == (length in z), "partition criterion")
        if masks:
            need(len(masks) == 1 << (len(z)-1), "partition multiplicity")
    for n in range(1, 500):
        need(abs(2*(3*n+2)-9*(n+1)) == 3*(n+1)+2, "q9 fold")


def ternary_step(a, z, bit):
    return 2*z + (1-2*bit)*3*(a+1)


def verify_ternary():
    for a in range(101):
        for z in range(-3*(a+2)+1, 3*(a+2)):
            if z % 3 == 0 or (z-a) % 2:
                continue
            if abs(z) < 3:
                need(abs(z) == (1 if a % 2 else 2), "split magnitude")
            for bit in (0, 1) if abs(z) < 3 else (int(z > 0),):
                w = ternary_step(a, z, bit)
                need(w % 3 != 0 and abs(w) < 3*(a+3) and (w-a-1) % 2 == 0,
                     "ternary transition")
                if bit == int(z > 0):
                    need(abs(w) == abs(2*abs(z)-3*(a+1)), "forced fold")
    for policy in (1, 2):
        paths = set()
        depth = 5 if policy == 1 else 3
        for plan in product((0, 1), repeat=depth):
            z, i, mask, prefix = -2, 0, 0, 0
            for a in range(1000):
                if a % policy == 0 and abs(z) < 3:
                    bit = plan[i]
                    i += 1
                else:
                    bit = int(z > 0)
                z = ternary_step(a, z, bit)
                mask = 2*mask + bit
                prefix = 2*prefix+(a+1)*bit
                need(2*(2*(1 << (a+1))-3*prefix) == z+3*(a+3), "ternary sum")
                if i == len(plan):
                    break
            need(i == len(plan), "finite split target")
            paths.add((a, mask))
        need(len(paths) == 1 << depth, "ternary separation")
    for q, expected in ((3, [3, 9, 17, 232]), (7, [8, 732])):
        u, times = 1, []
        for a in range(expected[-1]+1):
            ns = next_states(a+1, u, q)
            if len(ns) == 2:
                times.append(a)
            u = ns[-1]
        need(times == expected, "specific linear drought")


def verify_transition(n, q, r):
    states = next_states(n, r, q)
    d = 2*r-q*(n+1)
    need(len(states) == 1+int(abs(d) < q), "split criterion")
    for s in states:
        need((s - 2*r) % q == 0, "congruence")
        if q == 1:
            need(abs(2*s-n-2) == abs(2*abs(d)-n), "strict fold")


def self_test():
    for arg, code, message in [("77", 10, "VIOLATION: not balanced at 77"),
                               ("78", 0, "CONTROL_OK")]:
        result = subprocess.run([sys.executable, __file__, "--return", arg],
                                text=True, capture_output=True, check=False)
        if result.returncode != code or message not in result.stderr+result.stdout:
            raise SystemExit("fault/control calibration failed")
        print(result.stderr+result.stdout, end="")


def main():
    if "--self-test" in sys.argv:
        self_test()
        return
    if "--return" in sys.argv:
        verify_return(int(sys.argv[-1]))
        print("CONTROL_OK")
        return
    verify_ternary()
    prefix_partitions()
    for m in range(1, 11):
        verify_periodic(m)
    for a in list(range(3, 500))+[1000, 10001, 10**8, 10**15+1]:
        verify_forced(a, forced(a))
    for q in (1, 3, 5, 7, 9, 15):
        for n in range(1, 101):
            for r in range(1, q*(n+1)):
                verify_transition(n, q, r)
    zeros = orbit(200000)
    for n in zeros:
        verify_return(n)
    count = verify_choices(zeros[:7])
    const = {"returns": ", ".join(map(str, zeros)), "choices": str(count),
             "end": str(zeros[6])}
    print(json.dumps(const, sort_keys=True))
    print(f"q9 initial forced slack = {abs(2*forced(3)-45)-9}/9 = {(abs(2*forced(3)-45)-9)/9:.8f}")
    print("PASS")
    if "--manifest" in sys.argv:
        path = Path(__file__)
        record = {"script":path.name, "script_sha256":sha256(path.read_bytes()).hexdigest(),
                  "constants":const}
        path.with_name("constants.json").write_text(json.dumps(record, indent=2)+"\n")


if __name__ == "__main__":
    main()
