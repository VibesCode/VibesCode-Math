# Erdős 686, rows of four: the least square target is 2378²

**Status of the problem: open.** Erdős asked whether every integer N ≥ 2 can be written as N = (m+1)(m+2)⋯(m+k) / ((n+1)(n+2)⋯(n+k)) with k ≥ 2 and m ≥ n + k (formal-conjectures `Erdos686.erdos_686`). This result settles one narrow corner: rows of four (k = 4) and square targets N = s².

## The result

Lean proof (no native code): for products of four consecutive integers, the least square N = s² > 1 that is a ratio (m+1)…(m+4)/((n+1)…(n+4)) with m ≥ n+4 is 2378² (n = 32, m = 1679). The example 2378² was found by vilc on the Erdős problems forum (thread 686, March 2026); what is new here is the proof that no smaller square works. This is a partial case of Erdős 686, which remains open.

The example: 1680 · 1681 · 1682 · 1683 = 2378² · 33 · 34 · 35 · 36.

The statement is [`VibesCodeMath/Erdos686LeastSquare/Challenge.lean`](../VibesCodeMath/Erdos686LeastSquare/Challenge.lean), the proof is `Solution.lean`, and `Verify.lean` restates the claim, checks it with only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and checks that a second, separately written version of the statement (with `IsSquare N` and 1 < N < 2378²) is equivalent. It extends [rows of four for squares 4 to 81](../erdos-686-rows-of-four/RESULT.md) to the exact boundary.

## The idea

A row of four is a square minus one: (t+1)(t+2)(t+3)(t+4) = (t² + 5t + 5)² − 1. With V = n² + 5n + 5 and U = m² + 5m + 5, the equation N = s² becomes s²(V² − 1) = U² − 1, that is (sV − U)(sV + U) = s² − 1. The left factor is at least 1, so sV < s², which forces V < s and leaves at most 48 values of n for each s. For each of the 2376 × 48 pairs (s, n), the Lean kernel checks that s²(V² − 1) + 1 lies strictly between two consecutive squares, or, when it is a square U², that U does not come from a whole number m. Only s = 2378, n = 32 survives. The check runs by `decide +kernel` in 24 chunks, about 2 minutes, with no `native_decide`.

## Evidence outside Lean

- [`scripts/check.py`](scripts/check.py) and [`scripts/cells_divisors.py`](scripts/cells_divisors.py) repeat the bracketing and the divisor view in Python.
- [`scripts/second_search.py`](scripts/second_search.py), written separately, runs through every divisor pair of s² − 1 for 2 ≤ s ≤ 2378, which makes the search for each s complete. Its only solution with m ≥ n + 4 is (s, n, m) = (2378, 32, 1679). The same file also checks the Erdős 1056 witness (see [erdos-1056](../erdos-1056/RESULT.md)).
- [`scripts/brute.py`](scripts/brute.py) is a direct brute force for small n and m.

## Prior work and freshness

- vilc found 2378² on the Erdős problems forum (thread 686, 15 March 2026) by a search with n ≤ 200. That search could not show minimality, and the post claims none.
- formal-conjectures pull request 7915 (open) covers N = 4 and 25, a different statement.
- On 2026-11-29 we found no proof that no smaller square works, in Lean or on paper.
