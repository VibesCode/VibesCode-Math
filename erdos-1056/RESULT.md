# Erdős 1056 for every k from 2 to 16

**Status of the problem: open.** Erdős 1056, as stated in formal-conjectures (`Erdos1056.erdos_1056`), asks: for every k ≥ 2, is there a prime p and boundaries b₀ < b₁ < ⋯ < b_k such that the product of the integers in each interval [b_i, b_{i+1}) is ≡ 1 (mod p)? This result proves it for every k up to 16, in two steps: k ≤ 13 (November 29) and k ≤ 16 (November 30).

## The result for k ≤ 16 (2026-11-30)

Erdős Problem 1056 holds for every k from 2 to 16: a Lean 4 kernel proof (no native code) of the formal-conjectures statement restricted to 2 ≤ k ≤ 16. One witness serves all k: the prime 169916011 from OEIS A060427 (Paul J. Lee, 2026), whose 16 consecutive intervals are checked in 51 kernel-checked files. The full problem stays open.

The boundaries are 1309628, 18412282, 44736403, 44831452, 46789288, 57243055, 59449243, 86843188, 108076991, 108853378, 111309734, 121283196, 129898422, 144445797, 145598173, 151727984, 157387060. We computed them from p with [`scripts-k16/one.c`](scripts-k16/one.c): they are the 17 values j + 1 where j! mod p takes its most frequent residue, 140320727. They agree with the factorial values listed in Lee's repository Paulee314/erdos1056. The first k + 1 boundaries serve every k ≤ 16. A060427 currently ends at this term, so k = 16 is as far as the known witnesses go.

The proof is in [`VibesCodeMathLarge/Erdos1056UpTo16/`](../VibesCodeMathLarge/Erdos1056UpTo16/): `Challenge.lean` (the statement, with `Erdos1056.AllModProdEqualsOne` unchanged), `Core.lean`, the piece files `P00.lean` to `P50.lean`, `Solution.lean` and `Verify.lean`. `Verify.lean` restates the claim, checks it with only the standard axioms, and checks equivalence with a second, separately written version (boundaries as a function on ℕ).

**The idea.** About 156 million numbers have to be multiplied mod p inside the kernel. That is too much for one file, but the kernel's memory is used per file. So the range is cut into 204 pieces of at most 800,000 numbers (multiplied 8 at a time), four pieces per file, each `decide +kernel`. One chain of interval splits in `Solution.lean` joins them. Each piece file takes one to two minutes and about 10 GB of memory.

**Checking it.** The full kernel build is too large for `check.sh` and for the free CI machines, so it lives in a separate Lean library (`VibesCodeMathLarge`), built by [`check-large.sh`](../check-large.sh) one file at a time (about 70 minutes on 4 cores with 16 GB). `check.sh` does the cheap part on every push:
- `one.c` regenerates the 17 boundaries from p;
- [`scripts-k16/res.c`](scripts-k16/res.c), a separate program, computes every piece residue;
- [`scripts-k16/pieces_check.py`](scripts-k16/pieces_check.py) reads the 204 piece claims out of the Lean files and checks that they tile the 16 intervals with no gap, that each claimed residue matches `res.c`, and that the residues in each interval multiply to 1 mod p.

[`scripts-k16/verify.py`](scripts-k16/verify.py) multiplies each interval directly in Python big integers and checks primality with sympy. [`scripts-k16/gen.py`](scripts-k16/gen.py) generated the Lean files from [`scripts-k16/pieces.txt`](scripts-k16/pieces.txt).

## The result for k ≤ 13 (2026-11-29)

Lean proof (no native code) of the formal-conjectures statement of Erdős 1056 for every 2 ≤ k ≤ 13, with the witness prime 2374649 from OEIS A060427 (Earls; Andersen). k ≤ 12 was already in Lean (lefttosolve2/open-math-agents); the new case is k = 13. This is a partial case of Erdős 1056, which remains open.

The witness (not ours; OEIS A060427 a(13), Jens Kruse Andersen, 2007): p = 2374649 with boundaries 653599, 689780, 789934, 845578, 869140, 946502, 950027, 1410795, 1428148, 1505510, 1529072, 1584716, 1684870, 2374649. The first k + 1 boundaries serve every k ≤ 13.

The statement is [`VibesCodeMath/Erdos1056UpTo13/Challenge.lean`](../VibesCodeMath/Erdos1056UpTo13/Challenge.lean), using the upstream definition `Erdos1056.AllModProdEqualsOne` unchanged. `Solution.lean` is the proof, and `Verify.lean` restates the claim, checks it with only the standard axioms, and checks equivalence with a second, separately written version (boundaries as a function on ℕ, congruences written with `Nat.ModEq`).

## The idea for k ≤ 13

The product of the integers in [a, b) is (b − 1)!/(a − 1)!, so when everything stays below p, an interval product is ≡ 1 mod p exactly when the two factorials have the same residue. So k intervals with product ≡ 1 exist exactly when some residue of j! mod p occurs at least k + 1 times. For p = 2374649 the largest multiplicity is 14, enough for k = 13. In Lean, a short recursive product mod p is proved equal to the true product mod p, and the 13 interval products are checked in 77 kernel pieces of at most 25,000 steps each (`decide +kernel`), joined by `Finset.prod_Ico_consecutive`. Primality is by `norm_num`. About 1.5 minutes, no `native_decide`.

## Evidence outside Lean for k ≤ 13

- [`scripts/verify.py`](scripts/verify.py) multiplies each interval directly in big-integer blocks and reduces mod p: every product is 1.
- [`scripts/second_check.py`](scripts/second_check.py), written separately, counts the residues of j! mod p for all j < p and finds the largest multiplicity 14. (The same file also reruns the Erdős 686 least-square search.)
- [`scripts/w1056.c`](scripts/w1056.c), [`scripts/one.c`](scripts/one.c) and the generators `gen.py` and `genmain.py` produced the witness check and the Lean pieces.

## Prior work and freshness

- The prime 169916011 is OEIS A060427 a(16), from Paul J. Lee (October 2026; search code and data in Paulee314/erdos1056, which adds data, not a proof). On 2026-11-30 we found no other Lean proof for any k ≥ 13.

- k ≤ 12 is kernel-checked in lefttosolve2/open-math-agents with p = 52163, which lists k = 13 as open ("no witness known"; no prime below 600,000 works).
- formal-conjectures proves k = 2 and 3 only.
- The prime 2374649 is OEIS A060427 a(13) (sequence by Jason Earls; the term by Jens Kruse Andersen, 2007). The witness is theirs; what is new is the Lean proof for k = 13.
- On 2026-11-29 we found no Lean proof for k = 13 or beyond.
