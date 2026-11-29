# Erdős 1056 for every k from 2 to 13

**Status of the problem: open.** Erdős 1056, as stated in formal-conjectures (`Erdos1056.erdos_1056`), asks: for every k ≥ 2, is there a prime p and boundaries b₀ < b₁ < ⋯ < b_k such that the product of the integers in each interval [b_i, b_{i+1}) is ≡ 1 (mod p)? This result proves it for every k up to 13.

## The result

Lean proof (no native code) of the formal-conjectures statement of Erdős 1056 for every 2 ≤ k ≤ 13, with the witness prime 2374649 from OEIS A060427 (Earls; Andersen). k ≤ 12 was already in Lean (lefttosolve2/open-math-agents); the new case is k = 13. This is a partial case of Erdős 1056, which remains open.

The witness (not ours; OEIS A060427 a(13), Jens Kruse Andersen, 2007): p = 2374649 with boundaries 653599, 689780, 789934, 845578, 869140, 946502, 950027, 1410795, 1428148, 1505510, 1529072, 1584716, 1684870, 2374649. The first k + 1 boundaries serve every k ≤ 13.

The statement is [`VibesCodeMath/Erdos1056UpTo13/Challenge.lean`](../VibesCodeMath/Erdos1056UpTo13/Challenge.lean), using the upstream definition `Erdos1056.AllModProdEqualsOne` unchanged. `Solution.lean` is the proof, and `Verify.lean` restates the claim, checks it with only the standard axioms, and checks equivalence with a second, separately written version (boundaries as a function on ℕ, congruences written with `Nat.ModEq`).

## The idea

The product of the integers in [a, b) is (b − 1)!/(a − 1)!, so when everything stays below p, an interval product is ≡ 1 mod p exactly when the two factorials have the same residue. So k intervals with product ≡ 1 exist exactly when some residue of j! mod p occurs at least k + 1 times. For p = 2374649 the largest multiplicity is 14, enough for k = 13. In Lean, a short recursive product mod p is proved equal to the true product mod p, and the 13 interval products are checked in 77 kernel pieces of at most 25,000 steps each (`decide +kernel`), joined by `Finset.prod_Ico_consecutive`. Primality is by `norm_num`. About 1.5 minutes, no `native_decide`.

## Evidence outside Lean

- [`scripts/verify.py`](scripts/verify.py) multiplies each interval directly in big-integer blocks and reduces mod p: every product is 1.
- [`scripts/second_check.py`](scripts/second_check.py), written separately, counts the residues of j! mod p for all j < p and finds the largest multiplicity 14. (The same file also reruns the Erdős 686 least-square search.)
- [`scripts/w1056.c`](scripts/w1056.c), [`scripts/one.c`](scripts/one.c) and the generators `gen.py` and `genmain.py` produced the witness check and the Lean pieces.

## Prior work and freshness

- k ≤ 12 is kernel-checked in lefttosolve2/open-math-agents with p = 52163, which lists k = 13 as open ("no witness known"; no prime below 600,000 works).
- formal-conjectures proves k = 2 and 3 only.
- The prime 2374649 is OEIS A060427 a(13) (sequence by Jason Earls; the term by Jens Kruse Andersen, 2007). The witness is theirs; what is new is the Lean proof for k = 13.
- On 2026-11-29 we found no Lean proof for k = 13 or beyond.
