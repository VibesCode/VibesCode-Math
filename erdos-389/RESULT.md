# Erdős 389: the least k for every n from 1 to 11, checked in Lean

**Status of the problem: open.** Erdős 389 asks whether for every n there is a k ≥ 1 such that n(n+1)⋯(n+k−1) divides (n+k)⋯(n+2k−1). Bhavik Mehta computed the least such k for n ≤ 18 (OEIS A375071). Whether a k exists for every n is still unknown.

## The result

Lean proof (no native code): for each 1 ≤ n ≤ 11, the least k ≥ 1 with n(n+1)⋯(n+k−1) dividing (n+k)⋯(n+2k−1) is 1, 5, 4, 207, 206, 2475, 984, 8171, 8170, 45144, 45143. The values were computed by Bhavik Mehta (OEIS A375071). Minimality was previously in Lean only with native code for n ≥ 4 (formal-conjectures mehta_four; pedroteixeira/erdos-389-research for n up to 12). What is new is a kernel-only check. Erdős 389 remains open.

The statement is [`VibesCodeMath/Erdos389LeastK/Challenge.lean`](../VibesCodeMath/Erdos389LeastK/Challenge.lean), in the same `IsLeast` form as formal-conjectures `Erdos389.erdos_389.variants.mehta_four`. `Solution.lean` is the proof, and `Verify.lean` restates the claim, checks it with only the standard axioms, and checks equivalence with a second, separately written version. That second version is the same statement after unfolding (`0 < k` for `1 ≤ k`, and a `let`), so we also read the statement by hand: the list is read at position n − 1, so n = 1 gets 1 and n = 11 gets 45143.

## The idea

To show that a k is too small, one prime is enough: if some prime p divides the lower block n⋯(n+k−1) more times than the upper block (n+k)⋯(n+2k−1), the division fails. Legendre's formula gives these counts in a few divisions, since the blocks are ratios of factorials. So each of the 100,358 values of k below the answers carries one prime, 700 distinct primes in all, each checked prime by trial division, and each count is proved against Mathlib's `padicValNat`. At the answer itself the division is checked directly, with a balanced product tree and one remainder. The kernel check takes a few minutes and about 10 GB of memory. No `native_decide` is used.

## Evidence outside Lean

- [`scripts/valuations.c`](scripts/valuations.c), written separately, finds the least k for each n by Legendre valuations over all primes.
- [`scripts/bigint.py`](scripts/bigint.py) uses exact big-integer products and no primes at all.
- [`scripts/certs.py`](scripts/certs.py) finds the one-prime certificates, and [`scripts/gen.py`](scripts/gen.py) with [`scripts/core.lean`](scripts/core.lean) generated the Lean proof from them. [`scripts/proto.c`](scripts/proto.c) was a first prototype.
- [`A375071-bfile-head.txt`](A375071-bfile-head.txt) is the start of the OEIS list.

`check.sh` rebuilds the Lean proof, runs the valuation program and the certificate finder for all 11 values, runs the big-integer check for n ≤ 8, and compares them with the OEIS list.

## Prior work and freshness

- The values are Bhavik Mehta's (OEIS A375071, terms added in August 2024; later terms by others). formal-conjectures proves the case n = 4 (`mehta_four`) with `native_decide`, and its pull request 8335 (under review) adds n ≤ 7, also with native code.
- pedroteixeira/erdos-389-research proves the least k for n = 1 to 12. n = 1, 2, 3 are kernel-only there; n = 5 to 12 use `native_decide` (for example `MehtaTen.lean` and `MehtaEleven.lean`), and its own notes say no earlier formal proof covers n = 4 to 12 without it. It also proves, kernel-only, that some k exists for each n ≤ 35, without minimality.
- erdosproblems.com lists 389 as open. On 2026-11-30 we found no other kernel-only proof of minimality.
