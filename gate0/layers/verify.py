#!/usr/bin/env python3
"""Finite arithmetic for the split-layer restriction. No inference of infinite returns."""
import argparse
import hashlib
import json
import math
import subprocess
import sys
from fractions import Fraction
from pathlib import Path


LIMIT = 2000
PERIOD = 128
GAMMA = Fraction(87, 256)
MASK_RATE = Fraction(49, 128)
MAX_RUN = 5


def require(ok, label):
    if not ok:
        print("VIOLATION: " + label, file=sys.stderr)
        raise SystemExit(10)


def order(n):
    if not n:
        raise ValueError("zero has infinite order")
    return (n & -n).bit_length() - 1


def ones(n):
    return bin(n).count("1")


def period_mask():
    return sum(1 << (j + order(j)) for j in range(1, PERIOD))


def check_mask(mask, zeros, run):
    carry, word = divmod(mask, (1 << PERIOD) - 1)
    bits = format(word, "0128b")
    require(carry == 1, "period-carry")
    require(bits.count("0") >= zeros, "too-many-zeros")
    require(max(map(len, (bits+bits).split("1"))) <= run, "short-run")
    return bits


def witness(a, k, j, d):
    require(k < j and 0 < d < 1 << (j-k) and d % 2, "word-domain")
    s = sum((d >> i) << i for i in range(1, d.bit_length()))
    require(3*(j*d-s) == a*((1 << (j-k))-1), "wrong-word")


def cyclic_order(z):
    """Use coefficients of T-1 after reducing T^n = -1, with n half the length."""
    n = len(z)//2
    diff = [z[i]-z[i+n] for i in range(n)]
    if not any(diff):
        return None
    low = min(order(x) for x in diff if x)
    odd = sum(1 << i for i, x in enumerate(diff) if (x >> low) & 1)
    jump = n//2
    while jump:
        block = (1 << jump) - 1
        mask = block*((1 << n)-1)//((1 << (2*jump))-1)
        odd ^= (odd >> jump) & mask
        jump //= 2
    return n*low + order(odd)


def check_word_weight(word, n, extra=0):
    require(0 < word < 1 << n, "binary-domain")
    folded = word
    step = n//2
    while step:
        mask = ((1 << n)-1)//((1 << step)+1)
        folded ^= (folded >> step) & mask
        step //= 2
    require(ones(word) >= (1 << ones(order(folded))) + extra, "tight-weight")


def calibration(fault=""):
    check_mask(period_mask(), 50 + int(fault == "too-many-zeros"),
               MAX_RUN - int(fault == "short-run"))
    check_word_weight(65535, 16, int(fault == "tight-weight"))
    witness(2, 2, 10, 35 if fault == "wrong-word" else 33)
    witness(4, 2, 10, 59)
    witness(4, 2, 10, 75)
    check_band(12 if fault == "wider-band" else 11)


def self_test():
    for fault in ("wrong-word", "too-many-zeros", "short-run", "tight-weight", "wider-band"):
        test = subprocess.run([sys.executable, __file__, "--plant", fault],
                              capture_output=True, text=True, timeout=3)
        require(test.returncode == 10 and test.stderr.strip() == "VIOLATION: "+fault,
                "plant not detected "+fault)
        print(test.stderr.strip())
    calibration()
    print("CONTROL_OK")


def reverse_edges(a):
    rows = set()
    layers = []
    for j in range(2, LIMIT+1):
        if (3*j+a) % 2:
            continue
        states = {(3*j+a)//2}
        for k in range(j-1, 0, -1):
            if not states:
                break
            if j-k == j//2:
                layers.append(j)
            if a in states:
                rows.add((k, j))
            states = {x//2 for y in states for x in (y, y+3*k) if x % 2 == 0}
    return rows, layers


def screen(j, a, q, h):
    carries = {a}
    for l in range(h):
        carries = {y//2 for x in carries for bit in ((1,) if l == 0 else (0, 1))
                   for y in (x+bit*q*(j-l),) if y % 2 == 0}
        if not carries:
            break
    return bool(carries)


def check_band(radius):
    for j in range(-radius, radius+1):
        for a in (1, 2):
            require(not screen(j, a, 3, 24), "wider-band")
    require(screen(-3, 1, 3, 23) and screen(-12, 2, 3, 24), "band-boundaries")


def band_table():
    return [(h, j, a) for h in (23, 24) for j in range(-12, 13)
            for a in (1, 2) if screen(j, a, 3, h)]


def check_graph(ga, gb, layers):
    common = ga & gb
    require((2, 10) in common and (10, 140) in common, "common-chain")
    require((6, 10) in ga-gb and (6, 12) in gb-ga, "single-colour")
    require(not any((j, 2*j-k) in common for k, j in common), "common-AP")
    for a, edges in ((2, ga), (4, gb)):
        for k, j in edges:
            require(3*j <= a*((1 << (j-k))-1), "gap")
        require({j for k, j in edges if 2*k <= j} <= set(layers), "long-edge-screen")
    rank = [0]*(LIMIT+1)
    by_start = {k: ([], []) for k in range(1, LIMIT+1)}
    for side, graph in enumerate((ga, gb)):
        for k, j in graph:
            by_start[k][side].append(j)
    for k in range(LIMIT, 0, -1):
        rank[k] = min(max((1+rank[j] for j in side), default=0) for side in by_start[k])
    return max(rank)


def carry_minimum(w, i):
    """Minimize popcount(b) + 5 popcount(w+b mod 2^i) over all b."""
    low, high = 0, 6*i+1
    for digit in reversed(format(w % (1 << i), "0%db" % i)) if i else ():
        if digit == "0":
            low, high = min(low, high+MAX_RUN), high+1
        else:
            low, high = low+MAX_RUN, min(low+1, high)
    return min(low, high)


def check_screens():
    cases = 0
    for q in (1, 3, 5, 15):
        for a in range(1, 2*q):
            if math.gcd(q, a) != 1:
                continue
            for h in range(1, 10):
                modulus = 1 << h
                possible = set()
                for d in range(1, modulus, 2):
                    s = sum(i*(d & (1 << i)) for i in range(h))
                    possible.add(((q*s-a)*pow(q*d, -1, modulus)) % modulus)
                exact = {j for j in range(modulus) if screen(j, a, q, h)}
                require(exact == possible, "screen-residues")
                cases += modulus
    return cases


def check_histograms():
    cases = 0
    for i in range(8):
        n = 1 << i
        for s in range(2*n):
            weights = [(s-j) << j for j in range(i+1)]
            for start in ((0,), (0, 1), (0, 0, 2, 6), (0, 1, 4, 7, 8, 15)):
                x = [0]*(2*n)
                for v in start:
                    x[v % (2*n)] += 1
                val = cyclic_order(x)
                for w in weights:
                    x = [z+x[(l-w) % (2*n)] for l, z in enumerate(x)]
                    if val is not None:
                        if w % (2*n) == n:
                            val = None
                        else:
                            val += 1 << order(w) if w % (2*n) else n
                require(cyclic_order(x) == val, "valuation-product")
                if val is not None:
                    deficit = sum(max(len(start)-z, 0) for z in x)
                    require(2*deficit >= 1 << ones(val % n), "deficit")
                cases += 1
    return cases


def check_levels():
    for s in range(256):
        deleted = 0
        for j in range(256):
            v = order(512+s-j)
            if v in (1, 3, 5, 6, 7):
                deleted += 1
                t = j+4 if v == 6 else j+v
                require(t+order(512+s-t) == j+v, "duplicate-level")
                require(order(512+s-t) in (0, 2), "retained-level")
        require(deleted == 256*GAMMA, "class-count")
    cases = 0
    for i in (0, 1, 4, 31, 127, 128, 129, 255, 256, 257, 1024, 4096, 16384):
        for s in (i+1, 2*i+7, (1 << 20)+i+1, (1 << 24)+128, (1 << 24)+127):
            levels = [j+order(s-j) for j in range(i)]
            require(i-len({d for d in levels if d < i}) >= GAMMA*i-5, "loss")
            mod = 1 << i
            w = sum(1 << d for d in levels if d < i)
            minimum = carry_minimum(w, i)
            require(minimum >= MASK_RATE*i-240, "all-carries")
            if i <= 8:
                require(minimum == min(ones(b)+MAX_RUN*ones((w+b) % mod)
                                       for b in range(mod)), "carry-base")
            for b in (0, 1, mod-1, (-w) % mod, (1-w) % mod,
                      (mod//3-w) % mod, (mod//2-w) % mod, mod//7):
                c = (w+b) % mod
                require(ones(b)+MAX_RUN*ones(c) >= MASK_RATE*i-240, "carry-budget")
                cases += 1
    return cases


def check_recurrences():
    cases = 0
    for coeff, seed, period in (((-1, 2), (1, 3), 4), ((1, 1), (1, 2), 6),
                                ((3,), (1,), 2), ((1, -3, 3), (1, 4, 9), 8)):
        seq = list(seed)
        while len(seq) < period*1026 + len(seed):
            seq.append(sum(a*b for a, b in zip(coeff, seq[-len(coeff):])))
        v, r = min((order(seq[j+period]-seq[j]), j) for j in range(len(seed)))
        residues = {(seq[r+period*j]-seq[r]) % (1024 << v) for j in range(1024)}
        require(residues == {j << v for j in range(1024)}, "recurrence-lifting")
        cases += 1
    return cases


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--plant", choices=["wrong-word", "too-many-zeros", "wider-band",
                                           "short-run", "tight-weight"])
    parser.add_argument("--emit", action="store_true")
    parser.add_argument("--table", action="store_true")
    args = parser.parse_args()
    if args.plant:
        calibration(args.plant)
        return
    if args.self_test:
        self_test()
        return
    calibration()
    bits = check_mask(period_mask(), 50, MAX_RUN)
    ga, layers = reverse_edges(2)
    gb, complements = reverse_edges(4)
    require(layers == complements, "complementary screens")
    if args.table:
        print(json.dumps({"edges": [(a, k, j) for a, g in ((2, ga), (4, gb))
                                    for k, j in sorted(g)], "period": bits, "layers": layers,
                          "band": band_table()}))
        return
    for word in range(1, 1 << 16):
        check_word_weight(word, 16)
    require(MASK_RATE == Fraction(bits.count("0")-1, PERIOD), "mask-rate")
    exponent = 1/(1+(1-MASK_RATE/MAX_RUN)/GAMMA+Fraction(1, MAX_RUN))
    require(exponent > Fraction(43, 171), "exponent-gain")
    results = dict(limit=LIMIT, first=len(ga), second=len(gb), common=len(ga & gb),
                   depth=check_graph(ga, gb, layers), screens=check_screens(), layers=len(layers),
                   binary=(1 << 16)-1,
                   histograms=check_histograms(), carries=check_levels(),
                   recurrences=check_recurrences(), exponent=str(exponent),
                   mask=hex(int(bits, 2)), zeros=bits.count("0"), run=MAX_RUN,
                   band=min(abs(j) for h, j, a in band_table() if h == 24)-1)
    print(json.dumps(results, sort_keys=True))
    print("exponent %s = %.9f, reference 43/171 = %.9f" % (exponent, exponent, Fraction(43, 171)))
    if args.emit:
        src = Path(__file__)
        meta = dict(script=src.name, script_sha256=hashlib.sha256(src.read_bytes()).hexdigest(),
                    constants=results)
        src.with_name("constants.json").write_text(json.dumps(meta, indent=2, sort_keys=True)+"\n")
    print("PASS")


if __name__ == "__main__":
    main()
