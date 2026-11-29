# Erdős 340: the greedy Sidon sequence, its first 128 terms and its small differences, checked without native code

**Status of the problem: open.** Erdős 340 is about the greedy Sidon sequence A = 1, 2, 4, 8, 13, 21, 31, … (OEIS A005282, the Mian–Chowla sequence): how fast it grows, and which numbers are differences of two of its terms. This result is a kernel check of data, not progress on those questions.

## The result

Lean proof (no native code) that the formal-conjectures greedy Sidon sequence starts with the first 128 terms of OEIS A005282, and that every d ≤ 165 outside the first 18 terms of OEIS A080200 is a difference of two terms (including d = 22). The sequence and difference data are from OEIS A005282 and A080200; what is new is only a native-code-free Lean check. Erdős 340 remains open.

The 18 excluded numbers are 33, 88, 98, 99, 105, 106, 112, 126, 130, 132, 134, 150, 152, 154, 156, 162, 163, 165, the first terms of A080200 (conjectured never to be differences). Whether 33 is a difference is an open variant in formal-conjectures (`_33_mem_sub`).

The statement is [`VibesCodeMath/Erdos340GreedySidon/Challenge.lean`](../VibesCodeMath/Erdos340GreedySidon/Challenge.lean), about the upstream `Finset.greedySidon`. `Solution.lean` is the proof, and `Verify.lean` restates the claim, checks it with only the standard axioms, and checks equivalence with a second, separately written version.

## The idea

Each step of the greedy construction is certified: a set and its sums are stored as the bits of one natural number (an OR of shifts), so "this candidate makes no new repeated sum" is one AND equal to zero, and each rejected candidate is one nonzero AND. The kernel checks all 52,764 candidates this way in about 20 seconds (`decide +kernel`), and a table of witnesses gives the 147 differences.

## Evidence outside Lean

- [`scripts/L128.txt`](scripts/L128.txt) is the list of 128 terms used. A plain greedy construction in Python gives exactly these terms, and with them the d ≤ 165 that are not differences are exactly the 18 excluded numbers.

## Prior work and freshness

- formal-conjectures proves greedySidon at 2, 3, 4, 5 and 10, and d = 22 (`_22_mem_sub`, pull request 4330, merged 2026-06-26), all with `decide +native`.
- A native-free proof of d = 22 alone was proposed in formal-conjectures pull request 3273, which was closed without merging.
- On 2026-11-29 we found no native-free proof of the first 128 terms or of the differences up to 165.
