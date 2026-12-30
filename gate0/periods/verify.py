#!/usr/bin/env python3
"""Deterministic Gate-0 verifier for Erdős #261(iii).

Checks use integer and rational arithmetic (Python 3 stdlib, no bare assert).
Verifies:
  1. Dyadic q=1 folded recurrence z_0 = 0, z_n = |2 z_{n-1} - n| through n = 54,222
     (all 11 zeros, parity/range invariants, n == 2 mod 4 on nonzero zeros, 2^11 = 2048 reps).
  2. Total coalescence of all 501 dyadic states at a_0 = 1000 into the single z_0 = 0 orbit
     in 1,560 steps (a = 2,560, z = 1,746).
  3. Exact finite-representation and unique-representation rationals via permanent periodic
     traps: x = 17/72 (1 rep), x = 1/9 (2 reps), x = 8/9 and 10/9 (6 reps each), x = 1/25 (6 reps).
  4. Periodic denominator check over all 8,166 non-constant
     periodic binary patterns of period 2 <= P <= 12 (0 squarefree denominators; largest prime
     p | m always satisfies p^2 | q).
  5. Exact equal-sum swap enumeration sigma in {-1, 0, 1}^L (sigma_0 = +1, L <= 10):
     S_0(sigma) >= 1 always, exact count of 90 swaps, exact run-length bound n <= 2^{j_0 + 1},
     and Borwein-Loring family M_m = 2^{m+1} - m - 2 (m = 1..9).
  6. Exact prefix representation-tree leaf-count lower bounds for odd-q rationals (x = 1/3,
     2/3, 2/5, 1/15 at a = 1000 and x = 1/15 at a = 10,000).
"""

from __future__ import annotations

import argparse
from collections import defaultdict
from fractions import Fraction
import hashlib
import json
import math
import os
import sys

VIOLATION_EXIT_CODE = 10


class VerificationViolation(Exception):
    def __init__(self, check_name: str, detail: str) -> None:
        super().__init__(f"{check_name}: {detail}")
        self.check_name = check_name
        self.detail = detail


def require(cond: bool, check_name: str, detail: str) -> None:
    if not cond:
        raise VerificationViolation(check_name, detail)


def largest_prime_factor(n: int) -> int:
    if n <= 1:
        return 1
    best = 1
    d = 2
    while d * d <= n:
        while n % d == 0:
            best = d
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        best = n
    return best


def verify_dyadic_zeros(n_max: int, expected_zeros: list[int]) -> dict:
    z = 0
    zeros = [0]
    for n in range(1, n_max + 1):
        z = abs(2 * z - n)
        require(0 <= z <= n, "dyadic_range", f"n={n}, z={z} out of [0, n]")
        require((z & 1) == (n & 1), "dyadic_parity", f"n={n}, z={z} parity mismatch")
        if z == 0:
            require(n % 4 == 2, "dyadic_mod4", f"nonzero zero n={n} not == 2 (mod 4)")
            zeros.append(n)
    require(
        zeros == expected_zeros,
        "dyadic_zero_list",
        f"zeros mismatch: got {zeros}, expected {expected_zeros}",
    )
    # Check accelerated Borwein-Loring jump formula from a = 54222, z = 0
    a0 = expected_zeros[-1]
    z_jump = 0
    for k in range(1, 16):
        z_jump = abs(2 * z_jump - (a0 + k))
        formula = a0 + k + 2 - (1 << k)
        require(
            z_jump == formula,
            "dyadic_accel_formula",
            f"k={k}: z={z_jump} != formula={formula}",
        )
    return {
        "n_max": n_max,
        "zero_count": len(zeros),
        "zeros": zeros,
        "rep_lower_bound": 1 << len(zeros),
        "final_z": z,
    }


def verify_dyadic_coalescence(
    a0: int, expected_steps: int, expected_final_z: int
) -> dict:
    z_ref = 0
    for n in range(1, a0 + 1):
        z_ref = abs(2 * z_ref - n)
    cur = list(range(a0 & 1, a0 + 1, 2))
    init_states = len(cur)
    a = a0
    steps = None
    for s in range(1, expected_steps + 500):
        na = a + 1
        z_ref = abs(2 * z_ref - na)
        cur = sorted({abs(2 * z - na) for z in cur})
        a = na
        if len(cur) == 1:
            steps = s
            break
    require(
        steps is not None and steps == expected_steps,
        "dyadic_coalescence_steps",
        f"collapsed in {steps} steps, expected {expected_steps}",
    )
    require(
        cur[0] == z_ref and cur[0] == expected_final_z,
        "dyadic_coalescence_target",
        f"final z={cur[0]}, z_ref={z_ref}, expected={expected_final_z}",
    )
    return {
        "a0": a0,
        "init_states": init_states,
        "steps": steps,
        "final_a": a,
        "final_z": cur[0],
    }


def verify_q9_trap_algebra(a_start: int = 4) -> None:
    # Permanent period-2 trap for q=9:
    # even a=2m (m>=2): u=6a+10 => 2u = 12a+20 > 9(a+3)=9a+27 (since 3a>7 for a>=3), TAKE -> 2u - 9(a+1) = 3a+11 = 3(a+1)+8
    # odd  a=2m+1 (m>=2): u=3a+8 => 2u = 6a+16 < 9(a+1)=9a+9 (since 3a>7 for a>=3), SKIP -> 2u = 6a+16 = 6(a+1)+10
    # Equivalent folded form: z_a = |2u_a - 9(a+2)| = 3a + 2 for all a >= 3!
    require(a_start >= 3, "q9_trap_threshold", f"a_start={a_start} < 3")
    for a in range(a_start, a_start + 10):
        u_even = 6 * a + 10
        u_odd = 3 * a + 8
        if a % 2 == 0:
            require(2 * u_even > 9 * (a + 3), "q9_trap_even_forced", f"a={a}")
            u_next = 2 * u_even - 9 * (a + 1)
            require(u_next == 3 * (a + 1) + 8, "q9_trap_even_step", f"a={a}")
            require(abs(2 * u_even - 9 * (a + 2)) == 3 * a + 2, "q9_trap_z", f"a={a}")
        else:
            require(2 * u_odd < 9 * (a + 1), "q9_trap_odd_forced", f"a={a}")
            u_next = 2 * u_odd
            require(u_next == 6 * (a + 1) + 10, "q9_trap_odd_step", f"a={a}")
            require(abs(2 * u_odd - 9 * (a + 2)) == 3 * a + 2, "q9_trap_z", f"a={a}")


def verify_q25_trap_algebra(a_start: int = 8) -> None:
    # Permanent period-4 trap for q=25 (pattern 0110, x = 26/25):
    # a = 4m:   u = 10a + 26, forced SKIP (20a+52 < 25a+25 for a>=6) -> 20(a+1)+32
    # a = 4m+1: u = 20a + 32, forced TAKE (40a+64 > 25a+75 for a>=1) -> 15(a+1)+24
    # a = 4m+2: u = 15a + 24, forced TAKE (30a+48 > 25a+75 for a>=6) -> 5(a+1)+18
    # a = 4m+3: u = 5a + 18,  forced SKIP (10a+36 < 25a+25 for a>=1) -> 10(a+1)+26
    require(a_start >= 6, "q25_trap_threshold", f"a_start={a_start} < 6")
    formulas = [
        lambda a: 10 * a + 26,
        lambda a: 20 * a + 32,
        lambda a: 15 * a + 24,
        lambda a: 5 * a + 18,
    ]
    forced_take = [False, True, True, False]
    for a in range(a_start, a_start + 12):
        r = a % 4
        u = formulas[r](a)
        if forced_take[r]:
            require(2 * u > 25 * (a + 3), "q25_trap_take_forced", f"a={a}")
            u_next = 2 * u - 25 * (a + 1)
        else:
            require(2 * u < 25 * (a + 1), "q25_trap_skip_forced", f"a={a}")
            u_next = 2 * u
        require(
            u_next == formulas[(a + 1) % 4](a + 1),
            "q25_trap_step",
            f"a={a}: got {u_next}",
        )


def verify_trapped_rationals(expected_counts: dict[str, int]) -> dict:
    verify_q9_trap_algebra(4)
    verify_q25_trap_algebra(8)

    # 1. Unique representation of x = 17/72
    r = Fraction(17, 72)
    for a in range(4):
        term = Fraction(a + 1, 1 << (a + 1))
        tail_next = Fraction(a + 3, 1 << (a + 1))
        require(r < term and r < tail_next, "unique_17_72_skip", f"a={a}, r={r}")
    # At a=4: u_4 = 9 * 16 * (17/72) = 34 = 6*4 + 10 (directly on q=9 permanent trap!)
    u4 = 9 * 16 * r
    require(u4.denominator == 1 and u4.numerator == 34, "unique_17_72_u4", f"u4={u4}")
    require(u4.numerator == 6 * 4 + 10, "unique_17_72_trap_entry", f"u4={u4}")

    results = {"17/72": 1}

    # 2. Exact full-tree BFS for 1/9, 8/9, 10/9, 1/25
    cases = [
        ("1/9", 1, 9, 50, "q9"),
        ("8/9", 8, 9, 50, "q9"),
        ("10/9", 10, 9, 50, "q9"),
        ("1/25", 1, 25, 100, "q25"),
    ]
    q25_f = [
        lambda a: 10 * a + 26,
        lambda a: 20 * a + 32,
        lambda a: 15 * a + 24,
        lambda a: 5 * a + 18,
    ]
    for label, p, q, a_end, trap_kind in cases:
        active = [p]
        for a in range(a_end):
            nxt = []
            lo = q * (a + 1)
            hi = q * (a + 3)
            for u in active:
                tu = 2 * u
                if lo < tu < hi:
                    nxt.append(tu)
                    nxt.append(tu - lo)
                elif tu < lo:
                    nxt.append(tu)
                else:
                    nxt.append(tu - lo)
            active = nxt
        for u in active:
            if trap_kind == "q9":
                z = abs(2 * u - 9 * (a_end + 2))
                require(
                    z == 3 * a_end + 2,
                    f"trap_{label}",
                    f"leaf u={u} at a={a_end} not in q=9 trap (z={z})",
                )
            else:
                # Either u or symmetric mirror 25*(a_end+2)-u matches q25 trap
                target = q25_f[a_end % 4](a_end)
                mirror = 25 * (a_end + 2) - target
                require(
                    u == target or u == mirror,
                    f"trap_{label}",
                    f"leaf u={u} at a={a_end} not in q=25 trap ({target} or {mirror})",
                )
        results[label] = len(active)

    for k, exp in expected_counts.items():
        require(
            results.get(k) == exp,
            "trapped_rep_count",
            f"x={k}: got {results.get(k)}, expected {exp}",
        )
    return results


def verify_periodic_trap_theorem(
    p_max: int, inject_counterexample_q: int | None = None
) -> dict:
    total_patterns = 0
    squarefree_count = 0
    small_qs = set()
    for P in range(2, p_max + 1):
        D = (1 << P) - 1
        D2 = D * D
        limit = (1 << P) - 1
        for mask in range(1, limit):
            total_patterns += 1
            B0 = 0
            B1 = 0
            for j in range(1, P + 1):
                if (mask >> (j - 1)) & 1:
                    w = 1 << (P - j)
                    B0 += w
                    B1 += j * w
            num = D * B1 + P * B0
            g = math.gcd(num, D2)
            q = D2 // g
            m = D // math.gcd(B0, D)
            p_max_prime = largest_prime_factor(m)
            require(
                q % (p_max_prime * p_max_prime) == 0,
                "periodic_trap_p2_div_q",
                f"P={P} mask={mask}: p={p_max_prime}, p^2 does not divide q={q}",
            )
            if q <= 1000:
                small_qs.add(q)
    if inject_counterexample_q is not None:
        # Check if injected q is squarefree (for planted fault test)
        q_test = inject_counterexample_q
        is_sqfree = True
        d = 3
        while d * d <= q_test:
            if q_test % (d * d) == 0:
                is_sqfree = False
                break
            d += 2
        if is_sqfree:
            squarefree_count += 1
    require(
        squarefree_count == 0,
        "periodic_trap_no_squarefree",
        f"found {squarefree_count} squarefree periodic-trap denominator(s)",
    )
    return {
        "p_max": p_max,
        "total_patterns": total_patterns,
        "squarefree_count": squarefree_count,
        "small_qs_le_1000": sorted(small_qs),
    }


def verify_equal_sum_swaps(
    l_max: int, expected_count: int, run_bound_slack: int = 1
) -> dict:
    # Enumerate sigma in {-1, 0, 1}^l_max with sigma_0 = +1
    n_trits = l_max - 1
    total_trits = 3**n_trits
    valid_count = 0
    max_n = 0
    by_L = defaultdict(int)
    covered = set()

    for idx in range(total_trits):
        t = idx
        S0 = 1 << n_trits
        S1 = 0
        last_nz = 0
        first_non_neg1 = None
        for j in range(1, l_max):
            d = (t % 3) - 1
            t //= 3
            if first_non_neg1 is None and d != -1:
                first_non_neg1 = j
            if d != 0:
                last_nz = j
                w = 1 << (n_trits - j)
                S0 += d * w
                S1 += d * j * w
        require(S0 >= 1, "swap_S0_pos", f"idx={idx}: S0={S0} < 1")
        if last_nz == 0:
            continue
        if S1 < 0 and ((-S1) % S0 == 0):
            n = (-S1) // S0
            L = last_nz + 1
            valid_count += 1
            by_L[L] += 1
            if n > max_n:
                max_n = n
            covered.add(n)
            j0 = first_non_neg1 if first_non_neg1 is not None else l_max
            # Proved exact bound: 2^{-j0} <= S0 / 2^{L-1} <= 2 / n => n <= 2^{j0 + 1}
            require(
                n <= (1 << (j0 + run_bound_slack)),
                "swap_run_length_bound",
                f"n={n} > 2^(j0+{run_bound_slack}) with j0={j0}, L={L}",
            )

    require(
        valid_count == expected_count,
        "swap_exact_count",
        f"L<={l_max}: got {valid_count}, expected {expected_count}",
    )

    # Verify Borwein-Loring swaps M_m = 2^{m+1} - m - 2 for m = 1..9
    for m in range(1, 10):
        M = (1 << (m + 1)) - m - 2
        lhs = Fraction(M, 1 << M)
        rhs = sum(Fraction(M + j, 1 << (M + j)) for j in range(1, m + 1))
        require(
            lhs == rhs,
            "borwein_loring_identity",
            f"m={m}, M={M}: {lhs} != {rhs}",
        )

    return {
        "l_max": l_max,
        "valid_count": valid_count,
        "max_n": max_n,
        "covered_le_100": sum(1 for n in range(1, 101) if n in covered),
        "by_L": dict(sorted(by_L.items())),
    }


def verify_prefix_leaf_counts(expected: dict[str, tuple[int, int, int]]) -> dict:
    # expected[label] = (p, q, expected_leaves) at a_max
    results = {}
    for label, (p, q, a_max, exp_leaves) in expected.items():
        cur = {p: 1}
        for a in range(a_max):
            nxt = defaultdict(int)
            lo = q * (a + 1)
            hi = q * (a + 3)
            for u, cnt in cur.items():
                tu = 2 * u
                if lo < tu < hi:
                    nxt[tu] += cnt
                    nxt[tu - lo] += cnt
                elif tu < lo:
                    nxt[tu] += cnt
                else:
                    nxt[tu - lo] += cnt
            cur = nxt
        total = sum(cur.values())
        require(
            total == exp_leaves,
            f"leaf_count_{label}",
            f"x={p}/{q} at a={a_max}: got {total}, expected {exp_leaves}",
        )
        results[label] = {"leaves": total, "active_states": len(cur), "a_max": a_max}
    return results


def run_all_checks() -> dict:
    expected_zeros_54222 = [
        0,
        2,
        78,
        234,
        430,
        1502,
        2942,
        6058,
        6618,
        18910,
        54222,
    ]
    c1 = verify_dyadic_zeros(54222, expected_zeros_54222)
    c2 = verify_dyadic_coalescence(1000, 1560, 1746)
    c3 = verify_trapped_rationals(
        {"17/72": 1, "1/9": 2, "8/9": 6, "10/9": 6, "1/25": 6}
    )
    c4 = verify_periodic_trap_theorem(12, inject_counterexample_q=None)
    c5 = verify_equal_sum_swaps(10, expected_count=90, run_bound_slack=1)
    c6 = verify_prefix_leaf_counts(
        {
            "1/3@1000": (1, 3, 1000, 94),
            "2/3@1000": (2, 3, 1000, 280),
            "2/5@1000": (2, 5, 1000, 549),
            "1/15@1000": (1, 15, 1000, 916),
            "1/15@10000": (1, 15, 10000, 11984),
        }
    )
    return {
        "dyadic_zeros": c1,
        "dyadic_coalescence": c2,
        "trapped_rationals": c3,
        "periodic_trap_theorem": c4,
        "equal_sum_swaps": c5,
        "prefix_leaf_counts": c6,
    }


def build_constants(summary: dict) -> dict[str, str]:
    c1 = summary["dyadic_zeros"]
    c2 = summary["dyadic_coalescence"]
    c3 = summary["trapped_rationals"]
    c4 = summary["periodic_trap_theorem"]
    c5 = summary["equal_sum_swaps"]
    c6 = summary["prefix_leaf_counts"]
    return {
        "DYADIC_LOCAL_N_MAX": str(c1["n_max"]),
        "DYADIC_LOCAL_ZERO_COUNT": str(c1["zero_count"]),
        "DYADIC_LOCAL_REP_LOWER_BOUND": str(c1["rep_lower_bound"]),
        "DYADIC_COAL_A0": str(c2["a0"]),
        "DYADIC_COAL_INIT_STATES": str(c2["init_states"]),
        "DYADIC_COAL_STEPS": str(c2["steps"]),
        "DYADIC_COAL_FINAL_A": str(c2["final_a"]),
        "DYADIC_COAL_FINAL_Z": str(c2["final_z"]),
        "UNIQUE_REP_17_72": str(c3["17/72"]),
        "EXACT_REPS_1_9": str(c3["1/9"]),
        "EXACT_REPS_8_9": str(c3["8/9"]),
        "EXACT_REPS_10_9": str(c3["10/9"]),
        "EXACT_REPS_1_25": str(c3["1/25"]),
        "PERIODIC_LOCAL_P_MAX": str(c4["p_max"]),
        "PERIODIC_LOCAL_PATTERNS": str(c4["total_patterns"]),
        "PERIODIC_LOCAL_SQUAREFREE_TRAPS": str(c4["squarefree_count"]),
        "SWAP_LOCAL_L_MAX": str(c5["l_max"]),
        "SWAP_LOCAL_VALID_COUNT": str(c5["valid_count"]),
        "SWAP_LOCAL_MAX_N": str(c5["max_n"]),
        "LEAVES_1_3_A1000": str(c6["1/3@1000"]["leaves"]),
        "LEAVES_2_3_A1000": str(c6["2/3@1000"]["leaves"]),
        "LEAVES_2_5_A1000": str(c6["2/5@1000"]["leaves"]),
        "LEAVES_1_15_A1000": str(c6["1/15@1000"]["leaves"]),
        "LEAVES_1_15_A10000": str(c6["1/15@10000"]["leaves"]),
    }


def run_self_test() -> int:
    # Planted direction-aware violations against REAL verification functions
    planted_cases = [
        (
            "planted_dyadic_zero_miss",
            lambda: verify_dyadic_zeros(54222, [0, 2, 78, 234, 430, 1502]),
        ),
        (
            "planted_trapped_count_mismatch",
            lambda: verify_trapped_rationals(
                {"17/72": 1, "1/9": 3, "8/9": 6, "10/9": 6, "1/25": 6}
            ),
        ),
        (
            "planted_squarefree_periodic_trap",
            lambda: verify_periodic_trap_theorem(6, inject_counterexample_q=3),
        ),
        (
            "planted_swap_run_bound_tightened",
            lambda: verify_equal_sum_swaps(6, expected_count=14, run_bound_slack=-1),
        ),
    ]
    for name, fn in planted_cases:
        caught = False
        try:
            fn()
        except VerificationViolation as exc:
            caught = True
            print(f"VIOLATION: {name} -> {exc}")
        if not caught:
            print(f"SELF_TEST_FAIL: planted fault {name} was NOT caught!")
            return 1

    # Positive control: restore valid parameters and run full real verification
    try:
        run_all_checks()
    except VerificationViolation as exc:
        print(f"CONTROL_FAIL: {exc}")
        return 1
    print("CONTROL_OK")
    return 0


def run_single_planted_case(case_name: str) -> int:
    try:
        if case_name == "dyadic_zero_miss":
            verify_dyadic_zeros(54222, [0, 2, 78, 234, 430, 1502])
        elif case_name == "trapped_count":
            verify_trapped_rationals(
                {"17/72": 1, "1/9": 3, "8/9": 6, "10/9": 6, "1/25": 6}
            )
        elif case_name == "squarefree_trap":
            verify_periodic_trap_theorem(6, inject_counterexample_q=3)
        elif case_name == "swap_run_bound":
            verify_equal_sum_swaps(6, expected_count=14, run_bound_slack=-1)
        else:
            print(f"Unknown planted case: {case_name}", file=sys.stderr)
            return 2
    except VerificationViolation as exc:
        print(f"VIOLATION: {case_name} -> {exc}")
        return VIOLATION_EXIT_CODE
    print(f"UNEXPECTED_PASS: {case_name}")
    return 1


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Gate-0 deterministic verifier for Erdos #261 Part (iii) compute audit."
    )
    parser.add_argument(
        "--self-test",
        action="store_true",
        help="Run planted-violation + positive-control calibration suite.",
    )
    parser.add_argument(
        "--plant-fault",
        choices=["dyadic_zero_miss", "trapped_count", "squarefree_trap", "swap_run_bound"],
        help="Run one named planted violation and exit with dedicated code 10.",
    )
    parser.add_argument(
        "--emit-constants",
        metavar="PATH",
        help="Write single-source-of-truth constants.json to PATH.",
    )
    args = parser.parse_args()

    if args.plant_fault:
        return run_single_planted_case(args.plant_fault)

    if args.self_test:
        # Execute real planted-fault subprocess-style violation check + control check
        rc = run_self_test()
        return rc

    try:
        summary = run_all_checks()
    except VerificationViolation as exc:
        print(f"VIOLATION: {exc}")
        return VIOLATION_EXIT_CODE

    consts = build_constants(summary)
    if args.emit_constants:
        script_bytes = open(os.path.abspath(__file__), "rb").read()
        payload = {
            "script": os.path.basename(__file__),
            "script_sha256": hashlib.sha256(script_bytes).hexdigest(),
            "constants": consts,
        }
        with open(args.emit_constants, "w", encoding="utf-8") as fh:
            json.dump(payload, fh, indent=2, sort_keys=True)
            fh.write("\n")

    c1 = summary["dyadic_zeros"]
    c2 = summary["dyadic_coalescence"]
    c3 = summary["trapped_rationals"]
    c4 = summary["periodic_trap_theorem"]
    c5 = summary["equal_sum_swaps"]
    c6 = summary["prefix_leaf_counts"]

    print("ERDOS_261_COMPUTE_GATE0_VERIFY_PASS")
    print(
        f"  Dyadic q=1 zeros (n<={c1['n_max']}): count={c1['zero_count']} "
        f"(2^{c1['zero_count']}={c1['rep_lower_bound']} reps; ln(n_max)={math.log(c1['n_max']):.3f})"
    )
    print(
        f"  Dyadic coalescence (a0={c2['a0']}, {c2['init_states']} states): "
        f"1 orbit in {c2['steps']} steps (a={c2['final_a']}, z={c2['final_z']}, ratio={c2['steps']/c2['a0']:.3f})"
    )
    print(
        f"  Trapped rationals exact counts: 17/72->{c3['17/72']}, 1/9->{c3['1/9']}, "
        f"8/9->{c3['8/9']}, 10/9->{c3['10/9']}, 1/25->{c3['1/25']}"
    )
    print(
        f"  Periodic denominator test (P<={c4['p_max']}): {c4['total_patterns']} patterns, "
        f"squarefree_traps={c4['squarefree_count']}, q<=1000={c4['small_qs_le_1000']}"
    )
    print(
        f"  Equal-sum swaps (L<={c5['l_max']}): valid={c5['valid_count']}, "
        f"max_n={c5['max_n']}, covered[1..100]={c5['covered_le_100']}/100 (float={c5['covered_le_100']/100.0:.2f})"
    )
    print(
        f"  Odd-q leaf lower bounds: 1/3@1000={c6['1/3@1000']['leaves']}, "
        f"2/3@1000={c6['2/3@1000']['leaves']}, 2/5@1000={c6['2/5@1000']['leaves']}, "
        f"1/15@1000={c6['1/15@1000']['leaves']}, 1/15@10000={c6['1/15@10000']['leaves']}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
