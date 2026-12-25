# Erdős Problem #261 — Dual-Verified Exact Greedy Orbit Census through $N = 1{,}000{,}000$ (Discovery of Coalescing $1.45 \times 10^9$-Step Monster Orbit)

A dual-verified exact computational partial result for [Erdős Problem #261](https://www.erdosproblems.com/261), extending the EPAD working report (`/report/261`, $N = 100{,}000$) by **10×** and Tengely–Ulas–Zygadło (J. Number Theory 2020, $N = 10{,}000$) by **100×** to $N = 1{,}000{,}000$. Both asymptotic questions (whether all $n$ admit representations and whether some rational has $2^{\aleph_0}$ representations) remain open.

## Exact Greedy Orbit Reduction

For every $2 \le n \le N$, the exact integer recurrence $r_{n+1} = n$, $r_{a+1} = (2r_a) \bmod a$ selects exponent $a$ whenever $2r_a \ge a$. Termination at $r_{A(n)+1} = 0$ yields an exact finite representation:

$$\frac{n}{2^n} = \sum_{j=1}^{k(n)} \frac{a_j}{2^{a_j}}, \qquad n < a_1 < \dots < a_{k(n)} = A(n),\quad k(n) \ge 2.$$

For $n = 1$ (where $k \ge 2$ excludes the one-term greedy identity), the explicit witness $\frac{1}{2} = \frac{3}{2^3} + \frac{6}{2^6} + \frac{8}{2^8}$ holds.

## Key Discoveries through $N = 1{,}000{,}000$

1. **Exact termination for ALL $1 \le n \le 1{,}000{,}000$:**
   - Exact baseline match at $N = 100{,}000$ (`/report/261`): `tot_upd = 17,929,666,741`, `tot_k = 8,946,326,760`, `FNV-1a = 9f0a3e00dd8f0008`, `max_k = 285,549 @ 88,225`, `max_A = 659,488 @ 88,225`.
   - Through $N = 1{,}000{,}000$: **`tot_upd = 13,962,371,568,139`** (13.96 trillion recurrence updates), **`tot_k = 6,981,150,695,348`**, **`FNV-1a = 7fa94940fbae2fc1`**.
2. **First-ever split between `max_k` and `max_A` record holders:**
   - Below $10^5$, all 10 record holders were simultaneous for both $k(n)$ and $A(n)$.
   - Above $10^5$: `n = 139,162` sets `(k = 1,556,275, A = 3,254,286)`, then `n = 139,306` coalesces into the **exact same terminal exponent** `A = 3,254,286` with strictly larger `k = 1,556,911`; then `n = 489,626` sets a new `max_A = 3,437,088` with smaller `k = 1,473,399`!
3. **Discovery of a giant $1.45 \times 10^9$-step coalescing attractor orbit:**
   - First entered at **`n = 734,946`**: **`k = 724,312,764`**, **`A = 1,449,322,158`** (**2,197×** larger than `/report/261`'s `659,488`!).
   - **`8,743` distinct integers** $n \le 1{,}000{,}000$ survive past $a = 8{,}000{,}000$ and collapse onto just **2 distinct Markov states** at $a = 8{,}000{,}000$! For example, `n = 734,946` and `n = 735,433` coalesce after only 3,111 steps at `a = 738,057, r = 582,802` (`diff_k = 245`) and share the remaining 1.448 billion steps identically (`k = 724,312,764` vs `724,312,519`, both terminating at `A = 1,449,322,158`).

### New Strict Records above $N = 100{,}000$

| $n$ | $k(n)$ | $A(n)$ | Record Type |
| ---: | ---: | ---: | --- |
| `88,225` *(baseline)* | `285,549` | `659,488` | Simultaneous (`A`, `k`) |
| `139,162` | `1,556,275` | `3,254,286` | Simultaneous (`A`, `k`) |
| `139,306` | `1,556,911` | `3,254,286` | `k`-only record (coalesced `A`) |
| `489,626` | `1,473,399` | `3,437,088` | `A`-only record |
| `644,534` | `2,208,780` | `5,061,760` | Simultaneous (`A`, `k`) |
| **`734,946`** | **`724,312,764`** | **`1,449,322,158`** | **Simultaneous (`A`, `k`) — 1.45B-step attractor** |

## Exact Markov Coalescence Memoization & Dual Independent Verification

Because $r_{a+1} = (2r_a) \bmod a$ is deterministic and Markovian in $(a, r_a)$, any two orbits reaching a fixed checkpoint $a = C$ with the same remainder $r_C$ share identical remaining $(k_{\text{rem}}, A)$. Both engines use **different state representations, register widths, chunk orders, and distinct Markov checkpoints** ($C_A = 5{,}000{,}000$ vs $C_B = 8{,}000{,}000$) and agree bit-for-bit across all $999{,}999$ orbits ($2 \le n \le 1{,}000{,}000$):

| Engine | State Space & Width | SIMD Kernel | Markov Checkpoint | Cache Hits / Misses | Runtime (2 cores) | Exact FNV-1a |
| --- | --- | --- | ---: | ---: | ---: | --- |
| `engine_a.cpp` | Direct remainder $r_a$, 32-bit `int32_t` | 16-lane AVX2 + scalar fallback | `C_A = 5,000,000` | `43,277 / 3` | `100.458 s` | `7fa94940fbae2fc1` |
| `engine_b.cpp` | Deficit $d_a = a - r_a$, 64-bit `int64_t`, reverse chunks | 8-lane AVX2 + scalar fallback | `C_B = 8,000,000` | `8,741 / 2` | `303.283 s` | `7fa94940fbae2fc1` |

## Quick Verification (< 3 s, Python stdlib only)

```sh
python3 verify.py
python3 verify.py --self-test
```

`verify.py` checks $n = 1$, verifies the exact rational identity $n \cdot 2^{A-n} = \sum a \cdot 2^{A-a}$ for $2 \le n \le 120$, recomputes the exact FNV-1a digest for $2 \le n \le 2{,}000$, replays every record holder with $A \le 10^7$ directly in Python, verifies exact coalescence of `(734946, 735433)` at `(a = 738057, r = 582802)`, and validates all baseline and dual-engine records.

## Credits

- **EPAD Working Report (`/report/261`)**: Exact greedy reduction and verified census through $N = 100{,}000$ (`FNV-1a = 9f0a3e00dd8f0008`).
- **Tengely, Ulas, Zygadło (2020)** (`arXiv:2008.01501`) and **Borwein–Loring (1990)**: Greedy orbit formulation and verification through $N = 10{,}000$.
