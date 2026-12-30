# Erdős #261 — greedy orbits and continuum representations

**v0.2.0 · Partial results.** [Erdős #261(iii)](https://www.erdosproblems.com/261) asks for one rational number with at least continuum many distinct infinite representations as a sum of terms $j/2^j$. The Lean proofs give an equivalence at 1 and a sufficient condition at 2/3. **Both conditions remain unproved.** The all-positive-integers question in part (ii) also remains open.

The equivalence at 1 was already stated by Yi Yu. Kuprel reports a larger finite lower bound, and Left to Solve already has Lean work on the forward implication. See [prior work and the 2026-12-30 status check](PRIOR_WORK.md).

## What the two Lean modules prove

For [Fold261](lean/Fold261.lean), digit $i$ selects exponent $i+1$. If $P_n$ is the sum of the first $n$ selected-or-skipped weights, the signed balance starts at zero and satisfies $B_{n+1}=2B_n\pm(n+1)$, with subtraction on a take. The identity

$$1-P_n=\frac{n+2+B_n}{2^{n+1}}$$

explains why a path staying strictly inside $|B_n|<n+2$ represents 1. Its magnitude follows $Z_0=0$ and $Z_{n+1}=|2Z_n-(n+1)|$. At zero either digit keeps the path inside. Reaching the boundary forces a constant tail, which must be accounted for in the converse.

| Declaration in `Erdos261.Fold` | Result |
| --- | --- |
| `code_injective`, `lower2048` | Independent choices at eleven kernel-checked zeros through 54,222 give at least 2,048 distinct infinite representations of 1. |
| `countable_of_finite`, `continuum_iff` | Finitely many zeros imply at most countably many representations. Continuum many occur exactly when the zero set is infinite. |
| `zero_iff_partition` | Zero at step $n$ is equivalent to an equal partition of the first $n$ weights. |
| `periodic_isolation` | For a digit sequence periodic from $m$ with period $p>0$, agreement through the first $\max(m,2^{p+1})$ digits and equality of sums force equality everywhere. |
| `q9_escape` | A denominator-9 state satisfies the stated one-step escape identity at every level from 3 onward. |

[Third](lean/Third.lean) starts at signed state $-2$ for $x=2/3$. A split can be selected when the state has magnitude below 3. The predicate `Erdos261.Third.Closed S` requires zero in $S$ and a return to a selected split after either choice at every admissible selected split. Between selections the fold is forced. Under that hypothesis, `encode_injective` and `conditional` give continuum many representations of 2/3. No suitable $S$ is supplied.

### Alignment with Formal Conjectures

The [pinned statement](https://github.com/google-deepmind/formal-conjectures/blob/55848f67a084981e85b54a1503255c90211d06b1/FormalConjectures/ErdosProblems/261.lean) counts strictly increasing positive sequences indexed from zero, summable in ℚ with rational sum exactly $x$. Finite supports and reorderings do not add representations. Verification downloads the source, checks its SHA-256, then compares the representation definition and the conclusion of `Fold.reduction` byte for byte. That theorem adds the hypothesis `zeros.Infinite`. The comparison is textual across toolchains (upstream Lean 4.36.0, local 4.37.0). The project does not import upstream proofs.

## Reproduce the checks

On Linux with Git, Python 3.10+, GNU coreutils, elan and network access, run from a Git checkout

```sh
./verify.sh
```

This checks all tracked files against `SHA256SUMS`, scans the sources, runs the original Python verifier and its three fault tests, and replays [Gate 0](gate0/README.md). Lines marked `VIOLATION` during self-tests are expected rejections. The script fetches the mathlib cache, clears the local project build, builds both modules, replays each with `leanchecker`, verifies dependency pins and runs `#print axioms` on all 74 named declarations. Only subsets of `propext`, `Classical.choice` and `Quot.sound` pass. The mathlib dependency is pinned at `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`. Imported dependencies are trusted at their pins.

## Original million-case census

The unchanged [data](constants.json), [direct engine](engine_a.cpp), [deficit engine](engine_b.cpp) and [Python verifier](verify.py) cover the finite question. For $n\ge2$, start with $r_{n+1}=n$ and iterate $r_{a+1}=2r_a\bmod a$, taking $a$ if $2r_a\ge a$. At zero the chosen terms sum exactly to $n/2^n$. For $n=1$, use exponents 3, 6 and 8.

| Limit | Updates | Selected terms | FNV-1a |
| ---: | ---: | ---: | --- |
| 100,000 | 17,929,666,741 | 8,946,326,760 | `9f0a3e00dd8f0008` |
| 1,000,000 | 13,962,371,568,139 | 6,981,150,695,348 | `7fa94940fbae2fc1` |

At $n=734946$ the orbit selects 724,312,764 terms and ends at exponent 1,449,322,158. It shares the state $(a,r)=(738057,582802)$ with the orbit from 735,433. The verifier checks this meeting, exact identities through 120, a recomputed prefix through 2,000, selected record holders and consistency of the saved aggregates.

For a separate **full** recomputation on an AVX2 host, compare the last `DEC` line from A and the `ENGINE=B` line with the million-case row above. Omit `-mavx2` for the slower scalar code.

```sh
out=$(mktemp -d)
for i in a b; do
  g++ -std=c++17 -O3 -mavx2 -pthread "engine_$i.cpp" -o "$out/engine_$i"
  "$out/engine_$i" 1000000
done
```

**Author** Nicolas Fernando Martini <nmartini.dev@gmail.com>. See [citation metadata](CITATION.cff) and [license notices](LICENSE).
