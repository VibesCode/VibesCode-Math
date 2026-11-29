# Erdős 686, rows of four: no square target from 4 to 81

[Erdős problem 686](https://www.erdosproblems.com/686) asks which integers N ≥ 2 can be written as a ratio of two rows of k consecutive integers:

N = (m+1)(m+2)⋯(m+k) / ((n+1)(n+2)⋯(n+k)), with m ≥ n + k.

The problem is open in general.

## The result

For rows of four (k = 4), none of the eight squares N = 4, 9, 16, 25, 36, 49, 64, 81 can be written this way. This is one Lean proof covering all eight squares at once.

**Status:** **Proved** in Lean 4 + Mathlib, with only the standard axioms. It is a small, partial result, and the mathematics is known: the hyun-J-O/erdos-problems README cites earlier results from the problem's forum for k ≤ 4 and N = 4, 25, 49, 64, 81. We could not read the forum itself. Erdős 686 stays **open**.

## The idea

A row of four folds into a square minus one:

(t+1)(t+2)(t+3)(t+4) = (t² + 5t + 5)² − 1.

Write U = m² + 5m + 5 and V = n² + 5n + 5. If N = s², the equation becomes s²(V² − 1) = U² − 1, which is

(sV − U)(sV + U) = s² − 1.

The left factor is at least 1 and less than s, so the right factor is less than s². That forces 2sV ≤ s² + s − 2. Since V ≥ 5, this is impossible for s ≤ 9. The proof never uses m ≥ n + 4, so the claim holds even when the two rows overlap.

## Evidence

- [`VibesCodeMath/Erdos686RowsOfFour/Challenge.lean`](../VibesCodeMath/Erdos686RowsOfFour/Challenge.lean) holds the statement on its own, with the same product and ratio shape as formal-conjectures' `Erdos686.erdos_686`, at k = 4 and N = s² with 2 ≤ s ≤ 9.
- [`Solution.lean`](../VibesCodeMath/Erdos686RowsOfFour/Solution.lean) holds the proof.
- [`Verify.lean`](../VibesCodeMath/Erdos686RowsOfFour/Verify.lean) restates the claim and prints its axioms: `[propext, Classical.choice, Quot.sound]`. It also proves that a second, separately written version of the statement is equivalent to ours. That version lists the eight squares one by one, takes products over `Finset.range 4` and writes ratio = N.
- [`scripts/check.py`](scripts/check.py) is a plain search with exact integers, as a sanity check. It confirms the fold identity, finds no solution for the eight squares with n ≤ 200,000, and as a control finds the solutions for the non-square targets 14, 15 and 22. Log: [`logs/check-n200000.txt`](logs/check-n200000.txt).

## Prior work

- In Lean, the cases N = 4 and N = 25 at k = 4 are claimed in an open pull request to google-deepmind/formal-conjectures (#7915, by universe2explorer, not merged as of 2026-11-29). N = 25 at k = 4 is also in conjectures-io/conjectures-contribution, with the same square-gap idea.
- We found no Lean proof for the other six squares at k = 4, and no single statement covering all eight. Our GitHub code search was partly blocked, so that absence is weak evidence.
- We could not find who first gave the square-minus-one argument on paper, so we credit no one for it. Nothing has been posted to erdosproblems.com.
