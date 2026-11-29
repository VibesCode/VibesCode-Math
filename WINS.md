# Every result, by date

**24 results** so far: 5 proof, 5 partial, 1 certified computation, 11 computation, 2 search bound.

By field: Mathematics 24.

Each line links to the folder with the code, the logs and the write-up. The labels mean the same as on the [front page](README.md#how-to-read-the-labels). Token figures are measured, from [TOKENS.md](TOKENS.md); "shared" means one figure covers several lines. Where a line has an *Idea*, it is the key step in one sentence; a *Speed-up* appears only where it was measured against a plain method that gave the same answers. The same list, for programs and websites, is in [wins/wins.json](wins/wins.json).

## 2026-11-29 (1)

| Result | Field | What is new | Kind | Tokens |
| --- | --- | --- | --- | --- |
| [Erdős 686, rows of four](erdos-686-rows-of-four/RESULT.md) | Mathematics | Rows of four consecutive numbers can't have a ratio equal to any square from 4 to 81, in one Lean proof.<br>*Checked by:* Lean kernel, standard axioms only.<br>*Idea:* A row of four is a square minus one, so the equation factors as (sV − U)(sV + U) = s² − 1, which leaves no room for s ≤ 9. | 🧩 Partial | 6.8M |

## 2026-11-28 (5)

| Result | Field | What is new | Kind | Tokens |
| --- | --- | --- | --- | --- |
| [OEIS A263546](oeis-prime-index-sums/RESULT.md) | Mathematics | Thirteen new terms, complete up to all primes below 10^13.<br>*Checked by:* Two separately written programs over the full range, plus a third engine, agree. | 🔢 Computation | 30.5M shared |
| [OEIS A263076](oeis-prime-index-sums/RESULT.md) | Mathematics | Two new terms, complete up to π(10^13).<br>*Checked by:* Two separately written programs over the full range agree; a third rechecked the chunks with the new terms. | 🔢 Computation | 30.5M shared |
| [OEIS A153022](oeis-prime-index-sums/RESULT.md) | Mathematics | As we read the definition, three listed terms don't fit it, and the true next term is 41425567038.<br>*Checked by:* Two separately written programs over the full range, plus a third engine, agree. | 🔢 Computation | 30.5M shared |
| [Sun, p + 2^x + 47·2^y](sun-p-2x-k2y/RESULT.md) | Mathematics | Exactly 143 exceptions below 10^10, where one was known.<br>*Checked by:* Exact check of every listed exception; two separately written exhaustive programs agree. | 🔢 Computation | 24.7M |
| [Erdős 686 and 677](erdos-686-677/RESULT.md) | Mathematics | No solutions up to 10^1000 for 686 (N = 4 and 25) and up to 10^100 for 677, in the ranges stated.<br>*Checked by:* Three separately written programs agree; a search bound, not a proof.<br>*Idea:* Any large solution would be an unusually good rational approximation of a fixed root, and continued fractions list every such candidate. | 🔍 Search bound | 13.0M |

## 2026-11-27 (18)

| Result | Field | What is new | Kind | Tokens |
| --- | --- | --- | --- | --- |
| [Ono Cor. 1.2](tan-arctan-explicit/RESULT.md) | Mathematics | tan(arctan 1 + ⋯ + arctan n) is never a whole number for n ≥ 5 outside a known exceptional set, with Ono's unstated n₀ pinned to 5, in Lean.<br>*Checked by:* Lean kernel, standard axioms only.<br>*Idea:* Two distinct primes above 2n that divide numbers of the form 1 + k² rule out a whole-number value outside the exceptional set; twelve explicit primes cover small n and a Chebyshev-type count covers the rest. | ✅ Proof | 45.6M |
| [Erdős 707](erdos-707/RESULT.md) | Mathematics | Mueller's sets {0, 1, 3, 11} and {0, 1, 4, 11} can't sit inside a perfect difference set of even order, in Lean, with Hall's multiplier theorem.<br>*Checked by:* Lean kernel, standard axioms only.<br>*Idea:* Baer's polarity argument and Hall's multiplier theorem each force an extra element into the set, and that element repeats a difference. | 🧩 Partial | 20.8M |
| [Huber Sidon](huber-sidon/RESULT.md) | Mathematics | The largest Sidon set among the multinomial coefficients has size 83, 96 and 119 for n = 16, 17, 18.<br>*Checked by:* Lean kernel for the lower bounds; the upper bounds are SAT proofs verified by independent proof checkers.<br>*Idea:* Explicit sets give the lower bounds; the upper bounds are SAT unsatisfiability proofs, each verified by an independent proof checker. | 🧾 Certified computation | 19.4M |
| [Crystal uniqueness](crystal-uniqueness/RESULT.md) | Mathematics | Three results that rule out a number being a crystal in two places, for the cases stated.<br>*Checked by:* Lean kernel for the reduction; the other parts are computer-assisted proofs, not Lean-checked, with independent implementations that agree.<br>*Idea:* A Lean-checked reduction, then lower bounds for linear forms in logarithms with Baker–Davenport reduction, and a Pell equation for the chain k = 4. | 🧩 Partial | 51.9M |
| [OEIS A135508](oeis-a135508/RESULT.md) | Mathematics | McEachen's conjecture holds for an infinite family of primes, in Lean, and for every prime below 160,000.<br>*Checked by:* Lean kernel, standard axioms only.<br>*Idea:* A prime p can divide the product only through the factor added at step p − 2, which reduces the question to whether small primes divide early terms. | 🧩 Partial | 11.0M |
| [Sorting networks](sorting-network-size/RESULT.md) | Mathematics | Van Voorhis's 1972 lower bound on the size of sorting networks, checked in Lean; we found no earlier formal proof.<br>*Checked by:* Lean kernel, standard axioms only.<br>*Idea:* Follow the smallest input through the network: some wire's path meets at least ⌈log₂ n⌉ comparators, and removing it leaves a sorting network on n − 1 wires. | ✅ Proof | 13.2M |
| [OEIS A245212](oeis-a245212/RESULT.md) | Mathematics | The σ(n) conjecture is proved in Lean when the odd part of n has no repeated prime factor.<br>*Checked by:* Lean kernel, standard axioms only.<br>*Idea:* A parity argument: both sides are built from multiplicative functions, and when the odd part is squarefree one side is odd and the other even. | 🧩 Partial | 8.3M |
| [OEIS A120121–A120123](oeis-a120121/RESULT.md) | Mathematics | 139968 is the largest term in all three entries.<br>*Checked by:* Lean kernel for the digit bound; separately written exhaustive searches agree.<br>*Idea:* The digit product and digit sum depend only on which digits occur, so the search runs over digit multisets instead of numbers, up to a proved bound of 84 digits. | ✅ Proof | 14.5M shared |
| [OEIS A379397–A379400](oeis-a379397/RESULT.md) | Mathematics | The lists of numbers with exactly 2 to 5 ways of being written as a sum of up to nine positive cubes are complete.<br>*Checked by:* Lean kernel for the counting step, with Dickson's theorem cited as a hypothesis; separately written programs agree.<br>*Idea:* Dickson's eight-cubes theorem bounds how large such numbers can be, so an exact finite count settles each list. | ✅ Proof | 5.0M |
| [OEIS A066494 / A066516](oeis-a066494/RESULT.md) | Mathematics | Both lists are complete, with no Riemann hypothesis needed.<br>*Checked by:* Lean kernel for the reduction, with published bounds cited as hypotheses; two separately written programs agree.<br>*Idea:* Explicit bounds on prime gaps and on n/φ(n) rule out every n from 688,383 on, and a computation covers the rest. | ✅ Proof | 8.0M |
| [OEIS A058627](oeis-a058627/RESULT.md) | Mathematics | The 15 known numbers with φ(n) equal to the product of their digits are all of them.<br>*Checked by:* Three separately written searches agree; not Lean-checked.<br>*Idea:* n/φ(n) stays below 8.2586 when every prime factor p has p − 1 built from 2, 3, 5 and 7, which caps n at 41 digits and makes the search finite. | 🔢 Computation | 14.5M shared |
| [CA(179; 3, 39, 4)](covering-array-ca179/RESULT.md) | Mathematics | A covering array with 179 rows, one fewer than the best known on 2026-11-27.<br>*Checked by:* The array itself is the certificate, checked by two standalone checkers. | 🔢 Computation | 26.9M shared |
| [CA(216; 3, 11, 5)](covering-array-ca216/RESULT.md) | Mathematics | A covering array with 216 rows, two fewer than the best we found published.<br>*Checked by:* The array itself is the certificate, checked by two standalone checkers. | 🔢 Computation | 26.9M shared |
| [OEIS A392801 / A262783](oeis-a392801/RESULT.md) | Mathematics | The 14th term, past a search bound that stood since 2018.<br>*Checked by:* Exact closed-form check of the term; three separately written scans agree.<br>*Idea:* Closed Möbius formulas count and sum the squarefree numbers up to X exactly, with no sieve. | 🔢 Computation | 73.8M shared |
| [OEIS A073614](oeis-a073614/RESULT.md) | Mathematics | Two new terms, a(23) and a(24), and no others up to 10^13.<br>*Checked by:* Exact check of the terms; separately written sieves agree up to 10^13. | 🔢 Computation | 73.8M shared |
| [OEIS A224241](oeis-a224241/RESULT.md) | Mathematics | Three new terms below 1.4·10^12.<br>*Checked by:* Exact check of the terms; three separately written scans agree. | 🔢 Computation | 73.8M shared |
| [OEIS A226472](oeis-a226472/RESULT.md) | Mathematics | Three new terms below 10^11.<br>*Checked by:* Exact check of the terms; three separately written scans agree. | 🔢 Computation | 73.8M shared |
| [Erdős 261(ii)](erdos-261/RESULT.md) | Mathematics | The statement holds for every n up to a million.<br>*Checked by:* Separately written programs agree; a search bound, not a proof.<br>*Idea:* Each representation is a sequence of doubling steps that has to reach zero, so a search can follow the steps exactly. | 🔍 Search bound | 17.5M |

*This page is generated from [wins/ledger.tsv](wins/ledger.tsv) by `python3 wins/render.py`.*
