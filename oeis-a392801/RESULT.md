# OEIS A392801 and A262783: terms 14 to 18

- OEIS [A392801](https://oeis.org/A392801) (G. Martínez, January 2026; a(12)–a(13) by Eldar) lists the k such that the sum of the first k squarefree numbers is a perfect square.
- OEIS [A262783](https://oeis.org/A262783) (M. Marcus, 2015; a(12)–a(13) by G. Resta) lists those square sums.

Each entry has 13 terms. A262783 carries the comment "a(14) > 3*10^21. – Giovanni Resta, Aug 19 2018".

## The result

**A392801(14) = 65200913918** and **A262783(14) = 3496438273878606471921 = 59130688089²**, the sum of the squarefree numbers up to 107251204785. This is the first term beyond Resta's 2018 bound a(14) > 3·10^21. It was found by exhaustive search with independent programs and confirmed by an exact Möbius formula (computer-assisted).

The 65200913918th squarefree number is x = 107251204785 = 3·5·7150080319.

**Terms 15 to 18 (added 2026-11-30).** A392801(15..18) = 513621768234, 606351724374, 1407898935283, 2866001428232 and A262783(15..18) = 465803418379², 549900186093², 1276823096873², 2599175784252². These are all the terms whose last squarefree number is ≤ 4.8·10^12, found by exhaustive search with independent programs, and every term is confirmed by an exact Möbius formula (computer-assisted).

| n | A392801(n) = k | x, the k-th squarefree number | A262783(n) |
| --- | --- | --- | --- |
| 14 | 65200913918 | 107251204785 | 59130688089² |
| 15 | 513621768234 | 844873944185 | 465803418379² |
| 16 | 606351724374 | 997408607146 | 549900186093² |
| 17 | 1407898935283 | 2315900921539 | 1276823096873² |
| 18 | 2866001428232 | 4714383385183 | 2599175784252² |

**Status:** **computer-assisted**. It is **not formally verified**, and there is no Lean for this result. The claim that no other term lies in between rests on the exhaustive scans. No claim beyond x = 4.8·10^12.

## Evidence

- **Exact value, no sieving.** [`scripts/verify.py`](scripts/verify.py) evaluates two closed forms, where μ is the Möbius function:
  - Q(X) = Σ_{d≤√X} μ(d)⌊X/d²⌋ counts the squarefree numbers up to X.
  - S(X) = Σ μ(d)·d²·⌊X/d²⌋(⌊X/d²⌋+1)/2 is their sum.

  The script uses exact integers. It confirms Q(x) = 65200913918, S(x) = 59130688089², and S(x) − S(x−1) = x, so x is squarefree and is the k-th squarefree number. It also checks the known value Q(10^10) = 6079270942. [`scripts/qs.py`](scripts/qs.py) is a second implementation of the same forms ([`logs/formula-checks.txt`](logs/formula-checks.txt)).
- **Three independent exhaustive scans.** Each keeps a running count k and a 128-bit running sum, and tests the sum for being a square at every squarefree x.
  - [`scripts/sq1.c`](scripts/sq1.c) sieves multiples of p² in segments, filters by residues mod 64, 63, 65 and 11, and takes a corrected floating-point root.
  - [`scripts/sq2.c`](scripts/sq2.c) was written separately. It uses a bitset sieve over odd p² with a separate test mod 4, different filters (mod 256, 9, 5, 7, 13, 17) and a Newton root.
  - [`scripts/sqscan.c`](scripts/sqscan.c) is a third sieve, written independently of the other two. It ran in four chunks of x ≤ 1.1·10^11, each seeded from the closed-form (Q, S). Each chunk's end count and sum equal the closed-form values at the next boundary.

  All three find exactly the 13 known terms, then k = 65200913918, and nothing else. Logs are in [`logs/`](logs/). The scans by `sq1.c` and `sq2.c` also continue to x = 2·10^11 with no further hit, but only the range up to 1.1·10^11 was independently rechecked.
- **Terms 15 to 18.** [`scripts/verify_a15_a18.py`](scripts/verify_a15_a18.py) checks each of the four terms with the same closed forms ([`logs/formula-checks-a15-a18.txt`](logs/formula-checks-a15-a18.txt) has Q and S at x and x − 1). The range 1.1·10^11 < x ≤ 4.8·10^12 was scanned twice more, separately:
  - `sq1.c` and `sq2.c` ran in chunks of 10^11, each chunk seeded from the closed forms, and each chunk's end count and sum equal the closed-form values ([`logs/scan-to-9.6e12/`](logs/scan-to-9.6e12/), with the seeds in `starts.txt`). `sq2.c` reached 4.8·10^12; `sq1.c` reached 9.6·10^12 with no further term, but past 4.8·10^12 that rests on one program, so it is not claimed.
  - `sqscan.c` ran the whole range in eight chunks ([`logs/sqscan-1.1e11-4.8e12/`](logs/sqscan-1.1e11-4.8e12/)), with the same end checks.

  All three find exactly the four new terms and nothing else.
- The filters only skip sums that cannot be squares. A wrong filter table could miss a hit but never invent one. The second scan uses different filters, which covers that risk.

Usage for each scan program: `prog LO HI Q(LO) S(LO)` scans the squarefree x in (LO, HI]. For example, `./sq1 0 200000000000 0 0`. `check.sh` reruns `verify.py` and `verify_a15_a18.py`, runs all three scans up to x = 10^8, where they must give the first 11 terms, and reruns all three on a window of 10^8 around a(15), seeded from the closed forms, where each must find a(15) and end on the closed-form values.

## Freshness

On 2026-11-27, and again on 2026-11-30, both OEIS entries still had 13 terms. A search of the web and GitHub found none of the new numbers. The new terms have not been submitted to the OEIS.
