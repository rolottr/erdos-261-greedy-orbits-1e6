#!/usr/bin/env python3
"""Deterministic stdlib-only verifier for Erdos Problem #261 (exact greedy orbit recurrence)."""

import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


def greedy_orbit(n: int) -> tuple[int, int]:
    """Exact integer greedy recurrence r_{n+1} = n, r_{a+1} = (2*r_a) mod a."""
    r = n
    a = n + 1
    k = 0
    while r:
        r2 = r << 1
        if r2 >= a:
            r = r2 - a
            k += 1
        else:
            r = r2
        a += 1
    return k, a - 1


def greedy_orbit_check_identity(n: int) -> tuple[int, int]:
    """Verify exact equation n * 2^{A - n} = sum_{a selected} a * 2^{A - a}."""
    r = n
    a = n + 1
    sel = []
    while r:
        r2 = r << 1
        if r2 >= a:
            r = r2 - a
            sel.append(a)
        else:
            r = r2
        a += 1
    A = a - 1
    lhs = n << (A - n)
    rhs = sum(e << (A - e) for e in sel)
    if lhs != rhs or len(sel) < 2:
        raise AssertionError(f"VIOLATION: identity check failed at n={n}")
    return len(sel), A


def fnv_u64_le(h: int, v: int) -> int:
    for i in range(8):
        h ^= (v >> (8 * i)) & 0xFF
        h = (h * 1099511628211) & 0xFFFFFFFFFFFFFFFF
    return h


def run_check(data: dict) -> None:
    # 1. Explicit n = 1 witness: 1/2 = 3/2^3 + 6/2^6 + 8/2^8
    if (1 << 7) != (3 << 5) + (6 << 2) + 8:
        raise AssertionError("VIOLATION: n=1 witness failed")

    ea, eb = data["engine_a"], data["engine_b"]
    if ea["N"] != eb["N"] or ea["N"] != data["N"]:
        raise AssertionError("VIOLATION: N mismatch")
    for field in ("tot_upd", "tot_k", "max_k", "max_k_n", "max_A", "max_A_n", "fnv"):
        if ea[field] != eb[field]:
            raise AssertionError(f"VIOLATION: dual-engine mismatch on {field}: {ea[field]} != {eb[field]}")

    # 2. Exact /report/261 baseline at N = 100,000
    dec_by_n = {d["N"]: d for d in data["decades"]}
    b100 = dec_by_n[100000]
    if (
        b100["tot_upd"] != 17929666741
        or b100["tot_k"] != 8946326760
        or b100["max_k"] != 285549
        or b100["max_k_n"] != 88225
        or b100["max_A"] != 659488
        or b100["max_A_n"] != 88225
        or b100["fnv"] != "9f0a3e00dd8f0008"
    ):
        raise AssertionError("VIOLATION: EPAD /report/261 baseline mismatch at N=100,000")

    # 3. Verify exact algebraic equation for all 2 <= n <= 120
    for n in range(2, 121):
        greedy_orbit_check_identity(n)

    # 4. Verify exact FNV-1a digest & sums for all 2 <= n <= 2,000 against small_prefix_2000
    h = 14695981039346656037
    su = 0
    sk = 0
    for n in range(2, 2001):
        k, A = greedy_orbit(n)
        su += A - n
        sk += k
        h = fnv_u64_le(h, n)
        h = fnv_u64_le(h, k)
        h = fnv_u64_le(h, A)
    p2k = data["prefix_2000"]
    if su != p2k["tot_upd"] or sk != p2k["tot_k"] or f"{h:016x}" != p2k["fnv"]:
        raise AssertionError("VIOLATION: pure-Python N=2,000 prefix mismatch")

    # 5. Independently replay every record holder with A <= 10,000,000 in pure Python!
    for rec in data["record_holders"]:
        if rec["A"] <= 10_000_000:
            k, A = greedy_orbit(rec["n"])
            if k != rec["k"] or A != rec["A"]:
                raise AssertionError(
                    f"VIOLATION: record holder n={rec['n']} got ({k},{A}) != ({rec['k']},{rec['A']})"
                )

    # 6. Verify exact Markov coalescence of the giant 1.45B-step orbit pair (734946, 735433)
    coal = data["giant_coalescence"]
    n1, n2 = coal["n1"], coal["n2"]
    r1, a1, k1 = n1, n1 + 1, 0
    while a1 < n2 + 1:
        r2 = r1 << 1
        if r2 >= a1:
            r1 = r2 - a1
            k1 += 1
        else:
            r1 = r2
        a1 += 1
    r2s, k2 = n2, 0
    while r1 != r2s and a1 <= coal["coalesce_a"] + 10:
        t1 = r1 << 1
        if t1 >= a1:
            r1 = t1 - a1
            k1 += 1
        else:
            r1 = t1
        t2 = r2s << 1
        if t2 >= a1:
            r2s = t2 - a1
            k2 += 1
        else:
            r2s = t2
        a1 += 1
    if r1 != r2s or a1 != coal["coalesce_a"] or r1 != coal["coalesce_r"] or (k1 - k2) != coal["diff_k"]:
        raise AssertionError("VIOLATION: giant orbit coalescence check failed")


def self_test(data: dict) -> int:
    # Planted fault 1: corrupt dual-engine fnv
    bad1 = json.loads(json.dumps(data))
    bad1["engine_b"]["fnv"] = "0000000000000000"
    try:
        run_check(bad1)
        return 1
    except AssertionError as e:
        if "VIOLATION:" not in str(e):
            return 1

    # Planted fault 2: corrupt a replayed record holder's A(n)
    bad2 = json.loads(json.dumps(data))
    bad2["record_holders"][-2]["A"] += 2
    try:
        run_check(bad2)
        return 1
    except AssertionError as e:
        if "VIOLATION:" not in str(e):
            return 1

    # Planted fault 3: corrupt /report/261 baseline fnv
    bad3 = json.loads(json.dumps(data))
    for d in bad3["decades"]:
        if d["N"] == 100000:
            d["fnv"] = "ffffffffffffffff"
    try:
        run_check(bad3)
        return 1
    except AssertionError as e:
        if "VIOLATION:" not in str(e):
            return 1

    run_check(data)
    print("CONTROL_OK")
    return 0


def main() -> int:
    with open(os.path.join(HERE, "constants.json"), "r", encoding="utf-8") as f:
        data = json.load(f)
    if "--self-test" in sys.argv:
        return self_test(data)
    try:
        run_check(data)
    except AssertionError as e:
        print(str(e), file=sys.stderr)
        return 10
    print(
        f"VERIFIED: Erdos #261 exact greedy orbits through N={data['N']} "
        f"(tot_upd={data['engine_a']['tot_upd']}, fnv={data['engine_a']['fnv']})."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
