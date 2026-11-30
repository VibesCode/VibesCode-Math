# Erdős 1141: every n up to one million, with the exact list of members, checked in Lean

**Status of the problem: solved.** Erdős 1141 asks whether there are infinitely many n such that n − k² is prime for every k with k² < n and gcd(n, k) = 1. There are only finitely many: Alexeev, Putterman, Sawhney, Sellke and Valiant (arXiv:2604.06609, section 6, with an OpenAI model) proved it, and it has been formalised in Lean (Oriike; plby/lean-proofs; Jayyhk/erdos-lean). Those proofs give no explicit bound, so they do not say which n are the members.

## The result

Lean proof (no native code): for every n ≤ 1,000,000, n − k² is prime for every k with k² < n and gcd(n, k) = 1 exactly when n is 0 or one of the 41 terms of OEIS A214583 (Ruegg), the largest being 1722. Erdős 1141 was already settled (finitely many such n, proved in Lean by others), and OEIS reports no further terms below 10^10. What is new is only the exact list checked by the Lean kernel up to one million.

The members: 0 (with nothing to check), 3, 4, 6, 8, 12, 14, 18, 20, 24, 30, 32, 38, 42, 48, 54, 60, 62, 68, 72, 80, 84, 90, 98, 108, 110, 132, 138, 140, 150, 180, 182, 198, 252, 318, 360, 398, 468, 570, 572, 930, 1722.

The statement is [`VibesCodeMath/Erdos1141Members/Challenge.lean`](../VibesCodeMath/Erdos1141Members/Challenge.lean), using the formal-conjectures definition `Erdos1141.Erdos1141Prop` unchanged. `Solution.lean` is the proof, and `Verify.lean` restates the claim, checks it with only the standard axioms, and checks equivalence with a second, separately written version (with `Nat.gcd` and a `Finset`). That second version turned out to be the same statement after unfolding, so we also read the statement by hand: `Nat.Coprime n k` is gcd = 1, k runs over k² < n, and n − k² ≥ 1 there, so ℕ subtraction does no harm. 1 and 2 are not members (k = 0 gives 1 − 0 = 1, and k = 1 gives 2 − 1 = 1).

## The idea

Take k = 1 first. If n is odd, n − 1 is even; if n leaves remainder 4 on division by 6, n − 1 is a multiple of 3. So apart from a few small n, only n ≡ 0 or 2 (mod 6) need any search, a third of the range. For those, the kernel tries k = 1, 2, 3, … and tests n − k² with one gcd against 2·3·5·…·47, which finds a small factor almost at once. 117 harder n carry an explicit k and factor, and the 42 members are confirmed by trial division. The range is cut into 34 chunks. The kernel check takes a few minutes and about 10 GB of memory. No `native_decide` is used.

## Evidence outside Lean

- [`scripts/search.c`](scripts/search.c) searches directly with a prime sieve and finds the same 42 numbers up to 10^6.
- [`scripts/second.py`](scripts/second.py), written separately, tests every n with sympy's primality test.
- [`A214583-bfile.txt`](A214583-bfile.txt) is the OEIS list of the 41 terms.
- [`scripts/gen.py`](scripts/gen.py) with [`scripts/Head.tmpl`](scripts/Head.tmpl) generated the Lean proof; [`scripts/proto.py`](scripts/proto.py) was used to pick its parameters.

`check.sh` rebuilds the Lean proof, runs both programs on the whole range to 10^6, and compares them with the OEIS list.

## Prior work and freshness

- Finiteness: Alexeev, Putterman, Sawhney, Sellke, Valiant, arXiv:2604.06609, using Pollack (2017). Lean: Y. Oriike (credited by erdosproblems.com and formal-conjectures); plby/lean-proofs (`Erdos1141b`, unconditional, standard axioms, no bound); Jayyhk/erdos-lean lists 1141 as complete.
- OEIS A214583 (Hans Ruegg, 2012) lists the 41 terms, with the comment "No further terms < 10^10" (a search, not a proof). Leo Moser's question of whether 968 is the largest rests on an error, since 968 − 9 = 7·137.
- formal-conjectures checks single cases such as 968 and 1722 with native code. rjwalters/lean-genius checks the 41 known terms and the n up to 100 in Lean, taking finiteness as an axiom; it does not rule out the n between 1722 and 10^6.
- formal-conjectures pull request 8278 (open) states that 1722 is the largest term, assuming GRH plus a search, without a Lean proof.
- On 2026-11-30 we found no kernel-checked list or range check beyond these.
