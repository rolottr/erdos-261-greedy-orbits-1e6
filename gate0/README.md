# Gate 0 — finite arithmetic

Run `python3 gate0/check.py` from the repository root. The five directories each contain a verifier with a small certificate. The runner regenerates each certificate, including the verifier digest, in a temporary directory, compares it byte for byte and tests a set of deliberate errors. It also runs the terminal-mask tests. A passing run includes **16 expected rejections** across these six groups.

| Group | Finite checks | Faults |
| --- | --- | ---: |
| [fold](fold/verify.py) | Zeros through 200,000, 64 prefixes through 2,942, exact partitions through length 15, denominator-9 steps and finite branching plans at 2/3 | 1 |
| [returns](returns/verify.py) | Return words starting at levels 1–20 with gaps through 12 and odd denominators through 15, plus splicing and graph checks | 2 |
| [layers](layers/verify.py) | Return edges through 2,000 at slopes 2/3 and 4/3, modular filters, binary weights and carry tests | 5 |
| [graphs](graphs/verify.py) | Direct state reachability, paired edges through 300, finite trades, coalescence and splitting witnesses | 3 |
| [periods](periods/verify.py) | Periodic patterns through period 12, finite entry into forced tails, swaps and counts of surviving prefixes | 4 |
| [terminal masks](terminal_masks.py) | Binary suffix conditions and 73 cleared-denominator finite identities for part (ii) | 1 |

The return tables use an odd binary word $d$ of length at most $j-k$ and check

$$q\left(jd-\sum_{i\ge1}2^i\lfloor d/2^i\rfloor\right)=p(2^{j-k}-1).$$

This expresses a return from scaled residual $p$ at level $k$ to $p$ at level $j$ with the last digit taken. The [forward enumeration](returns/reference.py) and [layer replay](layers/reference.py) give separate calculations of the two tables. Graph split indices count the next digit, one above the corresponding zero index in the fold.

The tests cover finite samples. The periodic-tail checks verify entry and example transitions, and prefix counts concern finite words. Neither proves an infinite return property. The Lean results and their assumptions are listed [separately](../README.md).
