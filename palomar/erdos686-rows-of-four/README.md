# Erdős Problem 686 for rows of four: no square from 4 to 81 is a ratio

Erdős Problem 686 asks whether every integer N ≥ 2 can be written as

N = (m+1)(m+2)⋯(m+k) / ((n+1)(n+2)⋯(n+k)),  with k ≥ 2 and m ≥ n + k.

This package proves in Lean 4 with Mathlib, using only the standard axioms, that **for blocks of length k = 4, none of the squares 4, 9, 16, 25, 36, 49, 64, 81 can be written this way**.

This is a small partial result. The problem stays open. The cases N = 4 and N = 25 at k = 4 were already proved in Lean elsewhere (credited below). What this package adds is one statement and one short proof that cover all eight squares together.

## What is proved

`erdos_686_rows_of_four`: for every s with 2 ≤ s ≤ 9, there are no n and m ≥ n + 4 with s² = (m+1)(m+2)(m+3)(m+4) / ((n+1)(n+2)(n+3)(n+4)). The product and ratio follow the shape of `Erdos686.erdos_686` in google-deepmind/formal-conjectures, with k = 4 and N = s².

## The argument

A row of four consecutive numbers is a square minus one: (t+1)(t+2)(t+3)(t+4) = (t² + 5t + 5)² − 1. Write U and V for that square root at m and at n. The target N = s² turns the equation into s²(V² − 1) = U² − 1, so

(sV − U)(sV + U) = s² − 1.

The first factor d = sV − U must be at least 1, and then d < s and 2sV ≤ s² + s − 2. Since V ≥ 5, that needs s ≥ 10.

The limit s ≤ 9 belongs to this argument, not to the truth: some larger squares do occur, for example 1680·1681·1682·1683 = 2378² · 33·34·35·36.

## Checking

`Challenge.lean` holds the statement and `Solution.lean` the proof. `scripts/verify-comparator.sh` is a supplementary local check: it runs `lake comparator` with the kernels bundled in the Lean toolchain (Lean, NanoDa and con-ron). Palomar's own check uses its pinned kernel releases and its own protected Comparator configuration.

## Credits

- The problem: Paul Erdős; erdosproblems.com/686.
- Statement shape: google-deepmind/formal-conjectures, `FormalConjectures/ErdosProblems/686.lean`.
- Earlier Lean proofs of the k = 4 cases N = 4 and N = 25: formal-conjectures pull request #7915 (open when checked, Nov 29 2026). A proof of the N = 25 case also appears in conjectures-io/conjectures-contribution (`no_ratio_twenty_five_four`).
- The Lean proof here was written with AI assistance (Claude models, directed by VibesCode) and is checked by Lean. No human mathematician has reviewed it.

Licence: Apache-2.0 (see the repository root).
