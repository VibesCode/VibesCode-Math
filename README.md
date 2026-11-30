<div align="center">

# VibesCode-Math

**Open problems in number theory and combinatorics, worked on with AI and checked by machines that can't be fooled.**

[![Results](https://img.shields.io/badge/results-37-2ea44f)](#results-at-a-glance)
[![check](https://github.com/VibesCode/VibesCode-Math/actions/workflows/check.yml/badge.svg)](https://github.com/VibesCode/VibesCode-Math/actions/workflows/check.yml)
[![Lean 4](https://img.shields.io/badge/Lean_4-v4.33.1-4051b5)](lean-toolchain)
[![Mathlib](https://img.shields.io/badge/Mathlib-v4.33.1-4051b5)](lake-manifest.json)
[![Palomar](https://img.shields.io/badge/Palomar_registry-4_entries-8250df)](#registered-proofs)
[![AI-generated](https://img.shields.io/badge/AI--generated-Claude-d97757)](#whos-behind-this)
[![License](https://img.shields.io/badge/license-Apache--2.0-lightgrey)](LICENSE)

</div>

Every result here comes with something you can rerun yourself: a Lean 4 proof that the proof checker accepts, or an exact computation with its code and its log. Each one says plainly what is proved, what is only computed, and what is still open.

> [!NOTE]
> **What if** the hardest problems give way when you stop staring at the wall and look at the whole picture first?

## How to read the labels

| Label | What it means |
| --- | --- |
| ✅ **Proved** | A Lean 4 proof the kernel accepts, with no `sorry` and no extra axioms. Some results also use an exact search, or take a published theorem as a visible hypothesis. |
| 🧾 **Certified computation** | A finite computation whose answer comes with a certificate that an independent checker verified. |
| 🔢 **Computed** | Exact arithmetic with the code, the command and the log, cross-checked by independent programs. Not formally verified. |
| 🔍 **Search bound** | Nothing was found up to a stated size. That is evidence, not a proof, and the problem stays open. |
| 🧩 **Partial** | Some cases are settled; the full question stays open. |

## Results at a glance

| Result | In plain words | Kind | Registry |
| --- | --- | --- | --- |
| [Explicit Ono Corollary 1.2](tan-arctan-explicit/RESULT.md) | tan(arctan 1 + ⋯ + arctan n) is never a whole number for n ≥ 5, outside a known exceptional set. Ono proved it from some unstated n₀ on; we pin n₀ = 5. | ✅ Proved (Lean) | [000015](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000015) |
| [Erdős 707, Mueller's sets](erdos-707/RESULT.md) | Two small sets of numbers can't sit inside a perfect difference set of even order. Includes Hall's multiplier theorem in Lean. | ✅ Proved (Lean), partial | [000018](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000018) |
| [Huber's Sidon problem](huber-sidon/RESULT.md) | Among the multinomial coefficients, the largest set with all pairwise sums different has size 83, 96 and 119 for n = 16, 17, 18. | 🧾 Certified computation |  |
| [Crystal uniqueness](crystal-uniqueness/RESULT.md) | Three results that rule out a number being a "crystal" in two places, for the cases stated. | 🧩 Partial |  |
| [OEIS A135508](oeis-a135508/RESULT.md) | McEachen's conjecture holds for an infinite family of primes, and for every prime below 160,000. | ✅ Proved (Lean), partial | [000086](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000086) |
| [Sorting networks](sorting-network-size/RESULT.md) | A known 1972 lower bound on how many comparisons a sorting network needs, now checked in Lean. | ✅ Proved (Lean), known theorem | [000100](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000100) |
| [OEIS A245212](oeis-a245212/RESULT.md) | A conjecture about σ(n), proved when the odd part of n has no repeated prime factor. | ✅ Proved (Lean), partial |  |
| [OEIS A120121–A120123](oeis-a120121/RESULT.md) | 139968 really is the largest term, in all three entries. | ✅ Proved + exact search |  |
| [OEIS A379397–A379400](oeis-a379397/RESULT.md) | Numbers with exactly 2 to 5 ways of being written as nine cubes: the lists are complete. | ✅ Proved + exact search |  |
| [OEIS A066494 / A066516](oeis-a066494/RESULT.md) | Both lists are complete, with no Riemann hypothesis needed. | ✅ Proved + exact search |  |
| [OEIS A058627](oeis-a058627/RESULT.md) | The 15 known numbers with φ(n) = product of digits are all of them. | 🔢 Computed, complete list |  |
| [Covering array CA(179; 3, 39, 4)](covering-array-ca179/RESULT.md) | A test plan one run shorter than the best known on 2026-11-27 (179 instead of 180). | 🔢 Verified array |  |
| [Covering array CA(216; 3, 11, 5)](covering-array-ca216/RESULT.md) | A test plan with 216 runs, shorter than the 218 we found published. | 🔢 Verified array |  |
| [OEIS A392801 / A262783](oeis-a392801/RESULT.md) | Terms 14 to 18, past a bound that stood since 2018. | 🔢 Computed |  |
| [OEIS A073614](oeis-a073614/RESULT.md) | Two new terms, a(23) and a(24), and nothing else up to 10^13. | 🔢 Computed |  |
| [OEIS A263546](oeis-prime-index-sums/RESULT.md) | Thirteen new terms, complete up to all primes below 10^13. | 🔢 Computed |  |
| [OEIS A263076](oeis-prime-index-sums/RESULT.md) | Two new terms, complete up to π(10^13). | 🔢 Computed |  |
| [OEIS A153022](oeis-prime-index-sums/RESULT.md) | As we read the definition, three listed terms don't fit it; the true next term is 41425567038. | 🔢 Computed |  |
| [Sun's p + 2^x + 47·2^y](sun-p-2x-k2y/RESULT.md) | Exactly 143 exceptions below 10^10, where one was known. | 🔢 Computed |  |
| [OEIS A224241](oeis-a224241/RESULT.md) | Three new terms below 1.4·10^12. | 🔢 Computed |  |
| [OEIS A226472](oeis-a226472/RESULT.md) | Three new terms below 10^11. | 🔢 Computed |  |
| [Erdős 261(ii)](erdos-261/RESULT.md) | Holds for every n up to a million. | 🔍 Search bound |  |
| [Erdős 686, rows of four](erdos-686-rows-of-four/RESULT.md) | Rows of four consecutive numbers can't have a ratio equal to any square from 4 to 81. One Lean proof for all eight. | ✅ Proved (Lean), partial | |
| [Erdős 686 and 677](erdos-686-677/RESULT.md) | No solutions up to 10^1000 (686, N = 4 and 25) and 10^100 (677) for the ranges stated. | 🔍 Search bound |  |
| [Erdős 938](erdos-938/RESULT.md) | Exactly 346 runs of three consecutive powerful numbers in arithmetic progression below 10^19; 31 below 10^16 was the furthest count before. | 🔢 Computed |  |
| [Erdős 137, k = 4 and 5](erdos-137/RESULT.md) | No product of 4 or 5 consecutive integers up to 10^18 is powerful. | 🧾 Certified computation |  |
| [Erdős 931](erdos-931/RESULT.md) | The complete table, 257 pairs, of runs of consecutive integers whose products share the same primes, inside the stated bounds. | 🔢 Computed |  |
| [Erdős 913 / OEIS A359747](erdos-913/RESULT.md) | Every term up to 10^16, 2,099,547 in all, where the longest list before had 1,149. | 🔢 Computed; 🧾 certified to 10^14 |  |
| [Erdős 686, least square for rows of four](erdos-686-least-square/RESULT.md) | For rows of four, the smallest square ratio is 2378²: no smaller square works, now proved in Lean. | ✅ Proved (Lean), partial |  |
| [Oxley's circuit–cocircuit conjecture](oxley-circuit-cocircuit/RESULT.md) | Fu's k = 12 counterexample extends: the conjecture also fails at k = 16, 20, 24 and for infinitely many k. | 🧾 Certified computation + short proof |  |
| [Erdős 313, eleven primary pseudoperfect numbers](erdos-313/RESULT.md) | At least 11 numbers m have primes whose reciprocals add up to 1 − 1/m, now in Lean without native code, where Lean had 8. | ✅ Proved (Lean), partial |  |
| [Erdős 425 / OEIS A400464](erdos-425/RESULT.md) | Ten new terms, a(65) to a(74): the largest sets in {1..n} whose products of two distinct elements all differ. The sequence stopped at n = 64. | 🔢 Computed |  |
| [Erdős 389, least k for n up to 11](erdos-389/RESULT.md) | The least k with n(n+1)⋯(n+k−1) dividing the next k numbers, for every n from 1 to 11, now checked in Lean without native code. | ✅ Proved (Lean), partial |  |
| [Erdős 1141, members to one million](erdos-1141/RESULT.md) | Exactly 0 and the 41 known numbers up to a million have n − k² prime for every k coprime to n with k² < n; the full list is now checked in Lean. | ✅ Proved (Lean), finite range |  |
| [Erdős 1148, exceptions to one million](erdos-1148/RESULT.md) | Every n up to a million is x² + y² − z² with all three squares at most n, except 77 known numbers; the exact list is now checked in Lean. | ✅ Proved (Lean), finite range |  |
| [Erdős 1056, k up to 16](erdos-1056/RESULT.md) | The formal statement holds for every k from 2 to 16, as far as known witnesses go; k = 13 to 16 are new in Lean. | ✅ Proved (Lean), partial |  |
| [Erdős 340, greedy Sidon data](erdos-340-greedy-sidon/RESULT.md) | The first 128 terms and every difference up to 165, checked in Lean without native code. | ✅ Proved (Lean), data check |  |

<!-- wins-count -->
**37 results so far**, the latest on 2026-11-30. Every one, by date, is in [WINS.md](WINS.md).
<!-- /wins-count -->

The exact claims, with every caveat and credit, are in [Full claims](#full-claims) below and in each result's own write-up.

## Headline result

**An explicit form of Ono's Corollary 1.2, fully checked in Lean.**

Let x_n = tan(arctan 1 + arctan 2 + ⋯ + arctan n). For every n ≥ 5 outside Ono's exceptional set E = {n ≥ 5 : |x_n| > n/2 + 1}, x_n is not an integer.

K. Ono (arXiv:2607.05739, July 2026) proved this for n ≥ n₀, with an n₀ that is effective but not given. Here **n₀ = 5**. The whole proof is checked by the Lean kernel against the statement in DeepMind's [formal-conjectures](https://github.com/google-deepmind/formal-conjectures), and it uses only the standard axioms.

What it does not do: it does not settle the Amdeberhan–Medina–Moll conjecture that x_n is never an integer for n ≥ 5. It says nothing about n in E, and E is not known to be finite. The mathematics builds on Ono's lemmas. What is new is the explicit constant and a complete machine-checked proof.

Details: [`tan-arctan-explicit/RESULT.md`](tan-arctan-explicit/RESULT.md).

## Registered proofs

Four results are also packaged on their own and registered in the [Palomar registry](https://palomar-registry.org), which rechecks each Lean proof against its stated challenge:

| Entry | Result | Package |
| --- | --- | --- |
| [PALOMAR-2026-11-27-000015](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000015) | Explicit Ono Corollary 1.2 | [`palomar/tan-arctan-explicit/`](palomar/tan-arctan-explicit/) |
| [PALOMAR-2026-11-27-000018](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000018) | Erdős 707, Mueller's sets | [`palomar/erdos707-mueller-sets/`](palomar/erdos707-mueller-sets/) |
| [PALOMAR-2026-11-28-000086](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000086) | OEIS A135508, partial | [`palomar/a135508-partial/`](palomar/a135508-partial/) |
| [PALOMAR-2026-11-28-000100](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000100) | Sorting networks, Van Voorhis's recurrence | [`palomar/sorting-network-size/`](palomar/sorting-network-size/) |

## Full claims

<details>
<summary><b>Main results</b> (4)</summary>

| Result | Claim | Status |
| --- | --- | --- |
| [Explicit Ono Corollary 1.2](tan-arctan-explicit/RESULT.md) | For n ≥ 5 outside E, tan(arctan 1 + ⋯ + arctan n) is not an integer. | **Proved** in Lean 4 + Mathlib |
| [Erdős 707, Mueller's four-element sets](erdos-707/RESULT.md) | Peter Mueller's sets {0,1,3,11} and {0,1,4,11} (MathOverflow 502053), which lie in no Singer difference set, also lie in no perfect difference set of even order. {0,1,3,11} also lies in none whose order is divisible by 3. Both hold for any modulus, with no prime-power or Desarguesian assumption. For {0,1,3,11} the even-order case was noted by Mueller, following the Hall–Baer arguments of Alexeev and Mixon. New here: even order for {0,1,4,11}, order divisible by 3 for {0,1,3,11}, and a complete Lean formalization, including Hall's multiplier theorem for planar difference sets. | **Proved** in Lean 4 + Mathlib, as a partial result. The four-element question stays **open**. |
| [Huber's Sidon problem, s(17) = 96 and s(18) = 119](huber-sidon/RESULT.md) | The largest Sidon subset of the distinct multinomial coefficients n!/(p₁!⋯p_t!) has size s(16) = 83 (Huber's value, now with a checkable certificate), s(17) = 96 and s(18) = 119. This answers the first part of Huber's Question 14.3 (arXiv:2608.02667) and extends OEIS A398429 by two terms; the previous bound was s(17) ≥ 89, and nothing was known for n = 18. | **Computed and certified.** Lower bounds: explicit Sidon sets, **kernel-checked in Lean 4**. Upper bounds: SAT unsatisfiability proofs verified by independent proof checkers (LRAT and DRAT); for n = 16 and 17 with independent encodings and solvers, for n = 18 one encoding run by two solvers. Not Lean-checked. A finite computation, not a theorem about s(n) in general. |
| [Crystal uniqueness, partial results](crystal-uniqueness/RESULT.md) | For the crystal-components conjecture of Abrate, Barbero, Cerruti and Murru (arXiv:1601.03081, formal-conjectures `crystals_components_unique`): (1) no number is a crystal at two different addresses on chains k, k' ≤ 1000; (2) two chains whose units lie in the same real quadratic field never share a crystal, at any positions and with no bound on k; (3) no number is a crystal at position 1 of one chain and position 4 of another. (1) uses Matveev's lower bound for linear forms in three logarithms, a Baker–Davenport reduction and an exact check, in rigorous interval arithmetic with independent implementations; for the chain k = 4 a collision gives a generalized Pell equation whose solution classes were computed by two independent methods; (2) is an elementary size argument; (3) is a polynomial squeeze plus a finite check. The reduction of the conjecture to injectivity of (k, t) ↦ n_t(k) is checked in Lean. | **Partial result.** (1)–(3) are computer-assisted or written proofs, **not Lean-checked**; the reduction is **Proved** in Lean 4 + Mathlib. A second address on a chain k' > 1000 is not excluded, and the conjecture stays **open**. |

Supporting computation for the tangent theorem: an [exact check](tan-arctan-sum/RESULT.md) that tan(arctan 1 + ⋯ + arctan n) is not an integer for every 5 ≤ n ≤ 1.2·10⁸. It covers the members of E in that range, which the theorem leaves aside, including the twelve cases of Ono's Remark 3.3. The conjecture itself stays open.

</details>

<details>
<summary><b>Smaller results</b> (33)</summary>

| Result | Claim | Status |
| --- | --- | --- |
| [Covering array CA(179; 3, 39, 4)](covering-array-ca179/RESULT.md) | An explicit covering array with 179 rows, 39 columns, 4 symbols and strength 3, so CAN(3, 39, 4) ≤ 179. The best known bound was 180 (Seonbin Kim, Nov 2026, in the ca-tools table), and Colbourn's tables (Nov 2024 snapshot) gave 186. An upper bound only: no lower-bound or optimality claim. A modest record on one table entry. Found by computer search; the array file and a small standalone checker are included. | **Verified** by exhaustive check of all 9139 column triples in independent programs; computer-found, **not formally verified**. |
| [Covering array CA(216; 3, 11, 5)](covering-array-ca216/RESULT.md) | An explicit covering array with 216 rows, 11 columns, 5 symbols and strength 3, so CAN(3, 11, 5) ≤ 216. It improves the smallest value we could find, 218 (C. Dzoba, Oct 2026, github.com/dzoba/covering-arrays-2026); Colbourn's Nov 2024 table lists 225. Colbourn's live table could not be read. An upper bound only: no lower-bound or optimality claim. Found by computer search; the array file and a small standalone checker are included. | **Verified** by exhaustive check of all 165 column triples in independent programs; computer-found, **not formally verified**. |
| [OEIS A135508, McEachen's conjecture](oeis-a135508/RESULT.md) | McEachen's conjecture (OEIS A135508, formal-conjectures `OeisA135508.conjecture`) says a(p − 1) = p for every prime p with p − 2 not prime. We prove it for every such p where p − 2 has a prime factor below 400, an infinite family, and so for every prime p < 160,000. Earlier checks went to p < 20,000. The key reduction is due to others (Cloitre, arXiv:2510.18891, and public Lean work), as credited. | **Proved** in Lean 4 + Mathlib, as a partial result. The remaining primes stay **open**. |
| [OEIS A245212, squarefree odd part](oeis-a245212/RESULT.md) | The conjecture recorded in OEIS A245212 (formal-conjectures `OeisA245212.conjecture`) says a(n) = σ(n) exactly when n is a power of 2. We prove it when the odd part of n is squarefree. It is a short parity argument. We found no earlier proof, but it may be folklore. | **Proved** in Lean 4 + Mathlib, as a partial result. The other cases stay **open**. |
| [OEIS A120121–A120123, 139968 is the largest term](oeis-a120121/RESULT.md) | The numbers m equal to φ(P·S), φ(P)·S and P·φ(S), where P and S are the product and sum of m's decimal digits, are exactly {1, 2, 64, 384, 139968}, {1, 2, 24, 139968} and {1, 2, 672, 34992, 139968}. This proves the conjecture in all three entries (Firoozbakht, 2006) that 139968 is the largest term. A term has no zero digit and at most 84 digits (Bottomley's bound for A049101, 2000); an exhaustive search over digit multisets finishes it. The method is standard. | **Proved**: the digit bound in Lean 4 + Mathlib; the search by exact computation in several independent programs. |
| [OEIS A058627, φ(n) = product of digits](oeis-a058627/RESULT.md) | The 15 known terms 1, 24, …, 68796 of A058627 (Robert G. Wilson v, 2000) are all, so a(16) does not exist, closing the window 10¹³ < a(16) < 10⁶⁴ stated by G. Resta (2014). If φ(n) equals a digit product, every prime p dividing n has p − 1 7-smooth, so n/φ(n) < 8.2586 (exact computation with a rigorous tail bound); this limits terms to 41 digits (36 with a 2-adic refinement), and an exhaustive inverse-totient search by independent programs finds no further term. | **Computed**: elementary proof plus exhaustive search, computer-assisted; **not formally verified**. |
| [OEIS A379397–A379400, sums of nine cubes](oeis-a379397/RESULT.md) | The numbers with exactly k = 2, 3, 4, 5 representations as a sum of at most nine positive cubes (A379397–A379400) are finite sets, and the listed terms are complete. This proves Greathouse's conjecture that 455 is the last term of A379399. For each k every such n is below 240 + (9k+1)³, by Dickson's theorem; an exhaustive count finishes it. A direct extension of Alper Ferudun's argument for A379396 (k = 1). The same method gives complete lists for every k ≤ 20. | **Proved**: the counting step in Lean 4 + Mathlib with Dickson's theorem (1939) as an explicit hypothesis; the finite part by exact computation in several independent programs. |
| [OEIS A066494 and A066516, prime gaps and φ(n)](oeis-a066494/RESULT.md) | A066494 (prime(n+1) − prime(n) = φ(n)) is exactly {1, 3, 8, 9, 12, 18, 24}, and A066516 (g(σ(n)) = φ(n)) is exactly {1, 4, 5, 15, 18, 30, 36}, unconditionally. For A066516 the OEIS had this only on the Riemann hypothesis. For n ≥ 688,383, explicit bounds of Dusart and of Rosser–Schoenfeld force the gap below φ(n). The method is standard; the new part is only the explicit, complete closure. | **Proved**: the reduction in Lean 4 + Mathlib with the three published bounds as explicit hypotheses; n < 688,383 by exact computation in two independent programs. |
| [Erdős Problem 261(ii), checked to 10^6](erdos-261/RESULT.md) | A computer check that Erdős Problem 261(ii) holds for every n ≤ 10^6: each such n/2^n is a sum of k/2^k over at least two distinct k. This extends the published range n ≤ 10^4 (Tengely, Ulas and Zygadło, 2020) and the n ≤ 10^5 reported online by P. White (July 2026). The hardest case is n = 734946, whose representation uses terms up to n + 7,431,262. Checked by independent programs. | **Computed**: exhaustive search by independent programs, computer-assisted; **a computation, not a proof**, and the problem remains open. |
| [Erdős Problem 686, rows of four](erdos-686-rows-of-four/RESULT.md) | For rows of four (k = 4), none of the squares N = 4, 9, 16, 25, 36, 49, 64, 81 is (m+1)(m+2)(m+3)(m+4)/((n+1)(n+2)(n+3)(n+4)) with m ≥ n + 4: one Lean proof covering all eight squares. The mathematics is known: the hyun-J-O/erdos-problems README cites earlier results from the problem's forum for k ≤ 4 and N = 4, 25, 49, 64, 81. In Lean, N = 4 and N = 25 at k = 4 are claimed in an open formal-conjectures pull request (#7915, universe2explorer), and N = 25 also in conjectures-io/conjectures-contribution. Erdős 686 stays open. | **Proved** in Lean 4 + Mathlib, as a partial result. |
| [Erdős Problems 686 and 677, search bounds](erdos-686-677/RESULT.md) | For N = 4 and N = 25 and every 3 ≤ k ≤ 20, the equation (m+1)…(m+k) = N(n+1)…(n+k) has no solution with m ≥ n+k and n + (k+1)/2 ≤ 10^1000. For every 3 ≤ k ≤ 16, no two disjoint windows of k consecutive integers with n + (k+1)/2 ≤ 10^100 have equal lcm. Search bounds, not proofs; both problems remain open. For odd k = 5..13 a larger bound (10^10000) was already reported by hyun-J-O/erdos-problems with the same method; for 677, k = 3 is settled (Chan), k = 5 and k = 6 are claimed proved in unrefereed repos (k4its1t/erdos-677-length-five, MaxwellLaw/erdos-677-research), and laaielichter/erdos-677 searched to 10^8. New here, as far as we found: N = 25, k = 3, even k = 6..20 and k = 15, 17, 19 for both N, and the 677 range k = 7..16 to 10^100. | **Computed**: three independent exact programs, computer-assisted search bounds; **not formally verified**. |
| [Erdős Problem 938, consecutive powerful numbers in progression](erdos-938/RESULT.md) | There are exactly 346 progressions of three consecutive powerful numbers below 10^19 (62 below 10^17 and 152 below 10^18). The 10^14 count of 18 matches van Doorn, and the 10^15 and 10^16 counts (21 and 31) match counts posted on the Erdős problems forum. The powerful-number counts match OEIS A118896. Whether there are finitely many remains open. | **Computed**: two independent exact programs, computer-assisted; **not formally verified**; not a proof. |
| [Erdős Problem 137, k = 4 and 5](erdos-137/RESULT.md) | No product of 4 or 5 consecutive positive integers with largest factor at most 10^18 is powerful. Up to 10^18, the only run of four consecutive integers in which every prime ≥ 5 appears at least squared is 1, 2, 3, 4. A search for k = 3 was done by others (twinkevangelism/erdos-137-formal-search). Erdős 137 remains open. | **Certified computation**: a witness certificate passes a separate checker; two independent exact programs agree; **not formally verified**; not a proof. |
| [Erdős Problem 931, runs with equal prime sets](erdos-931/RESULT.md) | For 3 ≤ k2 ≤ k1 ≤ 12, n1 ≤ 10^7 and n1 + k1 ≤ n2 ≤ 1.1·10^8, there are exactly 257 pairs of runs (n1+1..n1+k1) and (n2+1..n2+k2) whose products have the same set of prime factors. All have n1 ≤ 2649, and the largest n2 is 893,023. For (4, 3) the count of 26 agrees with a count posted on the Erdős problems forum (12 Mar 2026). Erdős 931 remains open. | **Computed**: two independent exact programs, computer-assisted; **not formally verified**; not a proof. |
| [Erdős Problem 913, OEIS A359747 to 10^16](erdos-913/RESULT.md) | There are exactly 2,099,547 numbers n ≤ 10^16 for which all exponents in the prime factorisation of n(n+1) are distinct (OEIS A359747). The first 1000 agree with the OEIS b-file; an earlier scan to 5·10^7 (przchojecki/agentic-erdos) found 1149, as we do. Consistent with infinitely many terms; Erdős 913 remains open. | **Computed**: two independent exact programs to 10^16; **certified** to 10^14 by a witness certificate and a separate checker; **not formally verified**; not a proof. |
| [Erdős Problem 686, least square for rows of four](erdos-686-least-square/RESULT.md) | For products of four consecutive integers, the least square N = s² > 1 that is a ratio (m+1)…(m+4)/((n+1)…(n+4)) with m ≥ n+4 is 2378² (n = 32, m = 1679). The example 2378² was found by vilc on the Erdős problems forum (thread 686, March 2026); what is new is the proof that no smaller square works. Erdős 686 remains open. | **Proved** in Lean 4 + Mathlib, standard axioms only, no `native_decide`; partial |
| [Oxley's circuit–cocircuit intersection conjecture, k = 16, 20, 24 and infinitely many k](oxley-circuit-cocircuit/RESULT.md) | Fu's Golay-code argument (arXiv 2610.06033) extends to every doubly-even self-dual binary code with minimum distance at least 8, so Oxley's circuit–cocircuit intersection conjecture also fails at k = 16, 20, 24 (checked by computer) and, by the square-root bound for QR codes, for infinitely many k. Kingan and Lemos (2006) already used self-dual binary codes on this conjecture, and Fu found k = 12; the new part is the lemma for doubly-even codes with minimum distance at least 8, the cases k = 16, 20, 24 and the infinite family. We could not read the full text of Kingan and Lemos (2006), which is closed access; its abstract and the papers citing it describe no counterexample to the conjecture itself, and later sources still treat it as open. | **Certified computation**: a short proof by hand, and for each code a certificate checked by two separately written programs; **not formally verified** |
| [Erdős Problem 313, at least eleven primary pseudoperfect numbers](erdos-313/RESULT.md) | Lean proof (no native code) that there are at least 11 primary pseudoperfect numbers, in the formal-conjectures statement of Erdős 313 (upstream proves 8, the 8th with native code). The witnesses are OEIS A054377 terms, including the 38-digit term of Martins and Wang and the 61-digit term of Martins (2026). What is new is only the kernel-checked count. Erdős 313 remains open. | **Proved** in Lean 4 + Mathlib, standard axioms only, no `native_decide`; partial |
| [Erdős Problem 425, OEIS A400464 a(65..74)](erdos-425/RESULT.md) | A400464(65..74) = 32, 32, 33, 33, 33, 33, 34, 35, 36, 36 (largest subsets of {1..n} with distinct pairwise products; Erdős Problem 425), computed with three independent SAT/MaxSAT/CP solvers that agree. No proof certificate is recorded, so the upper bounds rest on solver agreement. Sequence by Seiichi Manyama. | **Computed**: three independent solvers agree; every lower-bound set is in the logs and checked; the upper bounds have **no proof certificate**; not a proof. |
| [Erdős Problem 389, least k for 1 ≤ n ≤ 11](erdos-389/RESULT.md) | For each 1 ≤ n ≤ 11, the least k ≥ 1 with n(n+1)⋯(n+k−1) dividing (n+k)⋯(n+2k−1) is 1, 5, 4, 207, 206, 2475, 984, 8171, 8170, 45144, 45143. The values were computed by Bhavik Mehta (OEIS A375071). Minimality was previously in Lean only with native code for n ≥ 4 (formal-conjectures mehta_four; pedroteixeira/erdos-389-research for n up to 12). What is new is a kernel-only check. Erdős 389 remains open. | **Proved** in Lean 4 + Mathlib, standard axioms only, no `native_decide`; partial |
| [Erdős Problem 1141, members up to one million](erdos-1141/RESULT.md) | For every n ≤ 1,000,000, n − k² is prime for every k with k² < n and gcd(n, k) = 1 exactly when n is 0 or one of the 41 terms of OEIS A214583 (Ruegg), the largest being 1722. Erdős 1141 was already settled (finitely many such n; Alexeev, Putterman, Sawhney, Sellke and Valiant, proved in Lean by Oriike and in plby/lean-proofs), and OEIS reports no further terms below 10^10. What is new is only the exact list checked by the Lean kernel up to one million. | **Proved** in Lean 4 + Mathlib, standard axioms only, no `native_decide`; a finite range |
| [Erdős Problem 1148, exceptions up to one million](erdos-1148/RESULT.md) | For every n ≤ 1,000,000, n can be written as x² + y² − z² with x², y², z² ≤ n unless n is one of the 77 numbers of OEIS A390380, the largest being 6563. Chojecki proved that every large n can be written this way (arXiv:2603.18087), and plby/lean-proofs formalised that, with an unstated bound. What is new is the exact list checked by the Lean kernel up to one million. | **Proved** in Lean 4 + Mathlib, standard axioms only, no `native_decide`; a finite range |
| [Erdős Problem 1056, 2 ≤ k ≤ 16](erdos-1056/RESULT.md) | Erdős Problem 1056 holds for every k from 2 to 16: a Lean 4 kernel proof (no native code) of the formal-conjectures statement restricted to 2 ≤ k ≤ 16. One witness serves all k: the prime 169916011 from OEIS A060427 (Paul J. Lee, 2026), whose 16 consecutive intervals are checked in 51 kernel-checked files. The full problem stays open. k ≤ 12 was already in Lean (lefttosolve2/open-math-agents); the earlier step k ≤ 13 uses the prime 2374649 (Earls; Andersen). No other Lean proof for k ≥ 13 found. | **Proved** in Lean 4 + Mathlib, standard axioms only, no `native_decide`; partial. The k ≤ 16 proof needs about 10 GB per file and is built by `check-large.sh`, not by every check run |
| [Erdős Problem 340, greedy Sidon sequence](erdos-340-greedy-sidon/RESULT.md) | The formal-conjectures greedy Sidon sequence starts with the first 128 terms of OEIS A005282, and every d ≤ 165 outside the first 18 terms of OEIS A080200 is a difference of two terms (including d = 22). The data are from A005282 and A080200; what is new is only a native-code-free Lean check. Erdős 340 remains open. | **Proved** in Lean 4 + Mathlib, standard axioms only, no `native_decide`; a check of known data |
| [OEIS A392801 and A262783, square sums of squarefree numbers, terms 14 to 18](oeis-a392801/RESULT.md) | A392801(14) = 65200913918 and A262783(14) = 3496438273878606471921 = 59130688089² (the sum of the squarefree numbers up to 107251204785). This is the first term beyond Resta's 2018 bound a(14) > 3·10^21, found by exhaustive search with independent programs and confirmed by an exact Möbius formula. A392801(15..18) = 513621768234, 606351724374, 1407898935283, 2866001428232 and A262783(15..18) = 465803418379², 549900186093², 1276823096873², 2599175784252². These are all the terms whose last squarefree number is ≤ 4.8·10^12, found by exhaustive search with independent programs, and every term is confirmed by an exact Möbius formula (computer-assisted). Sequences by G. Martínez and M. Marcus; earlier terms by Eldar and Resta. No claim beyond x = 4.8·10^12. | **Computed**: exact closed-form check plus three independent exhaustive scans, computer-assisted; **not formally verified**. |
| [OEIS A263546, j divides p₂ + p₄ + … + p₂ⱼ](oeis-prime-index-sums/RESULT.md) | Thirteen further terms of A263546 (275164386, 508494896, 522696353, 1487052875, 2995727915, 3070481703, 6925423062, 7161822550, 7631924173, 29158504547, 61241028049, 92197136467, 100242148211). These are all terms with j ≤ 173032768419 (all primes up to 10^13), by exhaustive search with independent programs (computer-assisted). Entry by Alkan (2015). | **Computed**: three exhaustive scans plus fixed-target checks, computer-assisted; **not formally verified**. |
| [OEIS A263076, (p₁ + … + pₙ)/n has fractional part 1/2](oeis-prime-index-sums/RESULT.md) | Two further terms of A263076, 1528366198 and 96227062386. These are all terms with n ≤ π(10^13) = 346065536839, by exhaustive search with independent programs (computer-assisted). | **Computed**: two full exhaustive scans plus a third on the hit chunks, computer-assisted; **not formally verified**. |
| [OEIS A153022, k+1 divides 1 + p₁² + … + pₖ²](oeis-prime-index-sums/RESULT.md) | As we read the definition: under the entry's definition (k+1 divides 1 + the sum of the squares of the first k primes, as in its example), the listed a(11)–a(13) do not qualify. Exact residues: 21015366399, 34587694346, 3633680201. Each of them satisfies the condition with the index shifted by one, (k+1) \| 1 + p₁² + … + pₖ₊₁²; that the shift explains them is our inference. The terms after a(10) up to k = π(10^13) are exactly one, 41425567038. Computer-assisted, two independent programs. Entry by Zizka (2008), extended by Johnson and Price (2013). | **Computed**: exact residues plus independent exhaustive scans, computer-assisted; **not formally verified**. |
| [Sun's p + 2^x + k·2^y, the k = 47 exceptions](sun-p-2x-k2y/RESULT.md) | For k = 47, the odd N < 10^10 not of the form p + 2^x + 47·2^y (p an odd prime, x, y ≥ 1) are exactly 143 numbers. The first, 22537515, was found by Q.-H. Hou. All 143 are divisible by 1365, an observation only, with no proof of infinitely many. For every other odd k ≤ 61 except k = 51 (exception 353, Sun), there is no exception below 10^10. For k = 3 this repeats Greathouse's 10^10 check. For k = 5 (A155904) there is none below 2·10^10. Exhaustive search with two independent programs (computer-assisted). Question by Sun (2009). | **Computed**: exact check of each listed number plus two independent exhaustive scans, computer-assisted; **not formally verified**. |
| [OEIS A224241, k² XOR (k+1)² and k² XOR (k+2)² both squares](oeis-a224241/RESULT.md) | Three further terms of A224241 (Ratushnyak, 2013): 248040136995, 790113072584 and 1176347566499. These are all the terms in (136622606520, 1.4·10^12), found by exhaustive search with independent programs (computer-assisted). This is consistent with, but no evidence of proof for, the entry's conjecture that the sequence is infinite. | **Computed**: exact big-integer check of each term plus three independent exhaustive scans, computer-assisted; **not formally verified**. |
| [OEIS A226472, n² XOR n(n+1)/2 a square](oeis-a226472/RESULT.md) | Three further terms of A226472 (Ratushnyak, 2013): 42286731641, 45162001983 and 90220224758. These are all terms in (22666693375, 10^11), found by exhaustive search with independent programs. The entry had 10 terms and the comment "No other terms below 2^35". Nothing is claimed beyond 10^11. | **Computed**: exact big-integer check of each term plus three independent exhaustive scans, computer-assisted; **not formally verified**. |
| [OEIS A073614, m·(prime(m)+1) a square](oeis-a073614/RESULT.md) | a(23) = 55185648700 (prime(m) = 1489415921531, m·(p+1) = 286695629220²), found by exhaustive search with independent programs. It extends the 2010 bound a(23) > π(10^12) (Donovan Johnson). Three sieves with no shared code cover the gap from a(22), and π(p) = m is confirmed by primecount with two algorithms. Also a(24) = 332955594488 (prime(m) = 9607832872831, m·(p+1) = 1788569737504²), and no further term with prime(m) ≤ 10^13, so a(25) > π(10^13). Found by exhaustive search with independent programs (computer-assisted). | **Computed**: exact arithmetic, primality by three methods, three independent scans, computer-assisted; **not formally verified**. |
| [Sorting networks, Van Voorhis's recurrence](sorting-network-size/RESULT.md) | A Lean 4 formalization of Van Voorhis's 1972 recurrence for the size of sorting networks: s(n) ≥ s(n−1) + ⌈log₂ n⌉, where s(n) is the minimum number of comparators in a sorting network on n inputs. Combined with Harder's verified value s(11) = 35 (given as an explicit hypothesis), it yields the lower bounds s(12) ≥ 39, …, s(32) ≥ 135 listed in Dobbelaere's table. This is a formalization of a known theorem; it gives no new bound. We found no earlier formal proof of this recurrence. | **Proved** in Lean 4 + Mathlib (standard axioms); s(11) ≥ 35 is an explicit hypothesis. |

</details>

## What each result cost to find

Measured usage of the Claude sessions that worked on each result, including dead ends and checks. Shared work, such as rechecking every result, searching for problems and preparing this repository, is listed separately in [TOKENS.md](TOKENS.md), which also says exactly what each number covers.

Each cell is tokens processed, with the output tokens (written by the model, reasoning included) in brackets.

| Result | Total | Claude Opus 5.5 | Claude Sonnet 5.5 | Claude Haiku 5.5 | Claude Fable 5.2 |
| --- | --- | --- | --- | --- | --- |
| Tangent sum, explicit n₀ = 5 | **45.6M** (490k out) | 39.1M (287k out) | 5.3M (90k out) | 0.7M (87k out) | 0.6M (25k out) |
| Erdős 707 (Mueller's sets) | **20.8M** (251k out) | 18.3M (170k out) | 2.0M (25k out) | 0.5M (55k out) | not used |
| Huber's Sidon problem, s(16), s(17), s(18) | **19.4M** (85k out) | 17.8M (57k out) | 1.6M (24k out) | 0.1M (4k out) | not used |
| Crystal uniqueness (partial) | **51.9M** (538k out) | 43.4M (343k out) | 7.8M (154k out) | 0.8M (42k out) | not used |
| OEIS A135508 | **11.0M** (80k out) | 9.5M (61k out) | 1.4M (9k out) | 0.1M (11k out) | not used |
| OEIS A245212 | **8.3M** (67k out) | 7.6M (56k out) | 0.7M (6k out) | 0.1M (5k out) | not used |
| OEIS A120121–A120123 and A058627 | **14.5M** (164k out) | 11.9M (87k out) | 2.6M (73k out) | <0.1M (4k out) | not used |
| OEIS A379397–A379400 | **5.0M** (56k out) | 3.4M (25k out) | 1.4M (17k out) | 0.2M (13k out) | not used |
| OEIS A066494 / A066516 | **8.0M** (114k out) | 5.3M (48k out) | 2.5M (44k out) | 0.3M (22k out) | not used |
| Sorting networks, Van Voorhis's recurrence | **13.2M** (141k out) | 10.9M (86k out) | 1.8M (21k out) | 0.4M (34k out) | not used |
| Covering arrays CA(179; 3, 39, 4) and CA(216; 3, 11, 5) | **26.9M** (155k out) | 25.3M (111k out) | 0.9M (14k out) | 0.7M (30k out) | not used |
| OEIS A226472, A073614, A392801, A262783, A224241 and Oxley's conjecture (k = 16, 20, 24) | **114.3M** (879k out) | 63.2M (277k out) | 48.0M (349k out) | 3.1M (253k out) | not used |
| Sun's p + 2^x + k·2^y, k = 47 | **24.7M** (122k out) | 21.2M (92k out) | 3.3M (24k out) | 0.2M (5k out) | not used |
| OEIS A263546, A263076 and A153022 | **30.5M** (94k out) | 30.5M (94k out) | not used | not used | not used |
| Erdős 261(ii), n ≤ 10^6 | **17.5M** (95k out) | 15.3M (69k out) | 2.1M (21k out) | 0.1M (5k out) | not used |
| Erdős 686, rows of four | **6.8M** (36k out) | 6.6M (36k out) | 0.2M (1k out) | not used | not used |
| Erdős 686 and 677 search bounds | **13.0M** (87k out) | 10.9M (70k out) | 2.1M (16k out) | <0.1M (1k out) | not used |
| Erdős 938, 137 (k = 4, 5), 931, 913 and 425 | **43.6M** (208k out) | 37.5M (152k out) | 6.0M (50k out) | 0.1M (5k out) | not used |
| Erdős 686 least square, 1056 (k ≤ 16), 340, 1148, 1141, 389 and 313 | **83.6M** (355k out) | 79.5M (316k out) | 4.0M (34k out) | 0.1M (5k out) | not used |

One session found A226472, A073614, A392801/A262783 and A224241 and also worked on other problems that gave no result here, so that figure is shared and covers the whole session. The same holds for the Sun row, whose session also tested other OEIS claims, and the A263546/A263076/A153022 row, whose session also scanned other entries with no result here (see [TOKENS.md](TOKENS.md)).

## Check it yourself

Toolchain: Lean 4 v4.33.1, Mathlib v4.33.1, formal-conjectures at commit `9097e2f`. All three are pinned in `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`.

```bash
git clone https://github.com/VibesCode/VibesCode-Math && cd VibesCode-Math
lake exe cache get   # download the Mathlib build cache
lake build
```

`lake build` prints the axioms of each result's `Verify.lean` check, and every one should read `[propext, Classical.choice, Quot.sound]`. The only `sorry`s are in the `Challenge.lean` files, which hold the statements on their own. Some results take cited theorems as explicit hypotheses of the Lean statement (Dickson's theorem for A379397–A379400; Dusart's and Rosser–Schoenfeld's bounds for A066494/A066516). Those hypotheses are visible in the statements and are not axioms.

What `check.sh` covers: it rebuilds every Lean proof in full and checks each printed axiom list, except the Erdős 1056 proof for k ≤ 16 (see below). For the computations it reruns the exact checks of each claimed value, and reruns every search program on a smaller range where the answers are known, comparing with the expected output. The full searches take from minutes to days, so they are not rerun there. Their commands and complete logs are in each result's folder, and each write-up says which separately written programs agree on the full range. The same script also runs on GitHub on every push, from a clean checkout ([`.github/workflows/check.yml`](.github/workflows/check.yml)).

Memory: several kernel proofs (A135508, Erdős 1148, 1141 and 389) check a large finite table and need about 10 GB of free memory. The Erdős 1056 proof for k ≤ 16 is larger still: 51 files of about 10 GB each. It lives in a separate Lean library, `VibesCodeMathLarge`, which the default build skips. `bash check-large.sh` builds it one file at a time (about 70 minutes on 4 cores with 16 GB) and checks its axioms. On every push, `check.sh` instead checks that the 204 piece claims in those files fit together and match a separate program.

The four [registered proofs](#registered-proofs) are also packaged on their own under [`palomar/`](palomar/). Each package uses Lean v4.35.0 and Mathlib only, with any formal-conjectures definitions copied in verbatim, and is checked with `lake comparator` (see its README). Each is a separate Lake project from the one at the repository root.

To rerun the computations as well, run `bash check.sh`. It needs a C compiler and Python 3. The crystal box programs take longer and are run separately (see [`crystal-uniqueness/RESULT.md`](crystal-uniqueness/RESULT.md)); they need mpmath and python-flint.

<details>
<summary><b>Repository layout</b></summary>

```
VibesCodeMath/TanArctanExplicit/
  Challenge.lean   the statement, exactly as in formal-conjectures (ends in sorry)
  Solution.lean    the proof
  Verify.lean      restates the claim, proves it from Solution.lean, prints the axioms used
tan-arctan-explicit/   write-up, plus scripts that check the definitions and show where the constants came from
tan-arctan-sum/        the exact computation to 1.2·10⁸: C and Python code, logs
VibesCodeMath/Erdos707/      Challenge, Solution, Verify for the Erdős 707 result
erdos-707/             write-up and a check that the definition is satisfiable
VibesCodeMath/OeisA135508/   Challenge, Solution, Verify for the A135508 result
oeis-a135508/          write-up and definition check
VibesCodeMath/OeisA245212/   Challenge, Solution, Verify for the A245212 result
oeis-a245212/          write-up, definition check and search code
VibesCodeMath/HuberSidon/   the Lean-checked Huber witnesses (core Lean checker), and Verify
huber-sidon/           write-up, witnesses, CNF generators and files, solver and checker logs
VibesCodeMath/CrystalUniqueness/   the Lean-checked reduction for the crystal conjecture, and Verify
crystal-uniqueness/    write-up, written proofs (proofs/) and the certifying programs with logs (scripts/)
VibesCodeMath/OeisA379397/   the counting step (Dickson's theorem as a hypothesis), and Verify
oeis-a379397/          write-up and the counting programs with logs
VibesCodeMath/OeisA066494/   Challenge, Solution, Verify for the A066494/A066516 reduction
oeis-a066494/          write-up and the check programs with logs
VibesCodeMath/OeisA120121/   Challenge, Solution, Verify for the A120121–A120123 digit bound
oeis-a120121/          write-up and the search programs with logs
oeis-a058627/          write-up and three search programs with logs (no Lean)
erdos-261/             write-up, three search programs, an exact Python check, and logs (no Lean)
VibesCodeMath/Erdos686RowsOfFour/   Challenge, Solution, Verify for the Erdős 686 rows-of-four result
erdos-686-rows-of-four/  write-up and a plain search check with its log
erdos-686-677/         write-up, three search programs with controls, and logs (no Lean)
erdos-938/             write-up, two enumerations, a separate per-progression check, a brute force, and logs (no Lean)
erdos-137/             write-up, three search programs, a brute force, the certificate generator and checker, and logs (no Lean)
erdos-931/             write-up, three search programs, a Python check, and logs (no Lean)
erdos-425/             write-up, three solver programs, a standard-library log check, and logs (no Lean)
erdos-913/             write-up, the full list of terms to 10^16, two programs, a brute force, a sample check, the certificate to 10^14 with its checker, and the OEIS b-file (no Lean)
VibesCodeMath/Erdos686LeastSquare/   Challenge, Solution, Verify for the 2378² result
erdos-686-least-square/  write-up and the Python checks
VibesCodeMath/Erdos1056UpTo13/   Challenge, Solution, Verify for Erdős 1056, k ≤ 13
VibesCodeMathLarge/Erdos1056UpTo16/   Challenge, Core, 51 piece files, Solution, Verify for Erdős 1056, k ≤ 16 (built by check-large.sh)
erdos-1056/            write-up, the witness checks and the generators of the Lean pieces (k ≤ 13 in scripts/, k ≤ 16 in scripts-k16/)
VibesCodeMath/Erdos340GreedySidon/   Challenge, Solution, Verify for the greedy Sidon data
erdos-340-greedy-sidon/  write-up and the 128-term list
VibesCodeMath/Erdos1148Exceptions/   Challenge, Solution, Verify for Erdős 1148 up to 10^6
VibesCodeMath/Erdos1141Members/      Challenge, Solution, Verify for Erdős 1141 up to 10^6
VibesCodeMath/Erdos389LeastK/        Challenge, Solution, Verify for Erdős 389, n from 1 to 11
VibesCodeMath/Erdos313ElevenPrimaryPseudoperfect/   Challenge, Solution, Verify for Erdős 313, eleven numbers
erdos-1148/            write-up, three programs, and the generators of the Lean proof
erdos-1141/            write-up, two programs, the OEIS list, and the generator of the Lean proof
erdos-389/             write-up, two programs, the certificate finder, and the generator of the Lean proof
erdos-313/             write-up, a separate check of the 11 numbers, the prime certificates, and the generator of the Lean proof
oxley-circuit-cocircuit/  write-up with the proof, the five codes and a control, three programs, and logs (no Lean)
oeis-a392801/          write-up, three scan programs, the exact Möbius formula check, and logs (no Lean)
sun-p-2x-k2y/          write-up, the k = 47 list, three search programs, exact Python checks, and logs (no Lean)
oeis-prime-index-sums/ write-up for A263546, A263076 and A153022, the scan programs, exact Python checks, and logs (no Lean)
oeis-a224241/          write-up, three scan programs, an exact Python check, and logs (no Lean)
oeis-a226472/          write-up, three scan programs, an exact Python check, and logs (no Lean)
oeis-a073614/          write-up, three sieve programs, an exact Python check, and logs (no Lean)
VibesCodeMath/SortingSize/   Basic (definitions), Challenge, Solution, Verify for the sorting-network recurrence
sorting-network-size/  write-up and an independent Python check with its output
covering-array-ca179/  the array CA(179; 3, 39, 4), its hash, two standalone checkers and the write-up (no Lean)
covering-array-ca216/  the array CA(216; 3, 11, 5), its hash, two standalone checkers and the write-up (no Lean)
check.sh               reruns everything except the large build
check-large.sh         builds the large kernel proofs (VibesCodeMathLarge), one file at a time
.github/workflows/     runs check.sh on GitHub on every push
TOKENS.md              measured token usage and models for each result
WINS.md                every result by date, generated from wins/ledger.tsv
wins/                  the ledger (one line per result), wins.json (the same list for programs), and the script that checks them and writes WINS.md
palomar/tan-arctan-explicit/   the headline theorem as a standalone package for the Palomar registry
palomar/erdos707-mueller-sets/  the Erdős 707 result, the same way
palomar/a135508-partial/       the A135508 partial result, the same way
palomar/sorting-network-size/  the sorting-network recurrence, the same way
palomar/erdos686-rows-of-four/  the Erdős 686 rows-of-four proof, packaged the same way (not registered)
                               (all four: Lean v4.35.0, Mathlib only, checked with Comparator)
```

</details>

## Who's behind this

I'm VibesCode. I'm not a mathematician. I'd call what I do *reasoning engineering*: I direct AI systems toward open problems, and nothing is published here until a proof checker or an independent computation has confirmed it.

I believe the door is open now. Anyone with curiosity and creativity can contribute to mathematics, with or without a degree, as long as the work can be verified. Every result in this repo can be verified.

The work is AI-generated using Claude models, directed by VibesCode. The mathematics we build on is credited in each result.

## License

Apache-2.0. See [LICENSE](LICENSE).
