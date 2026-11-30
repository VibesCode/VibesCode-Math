# Erdős 313: at least eleven primary pseudoperfect numbers, checked in Lean

**Status of the problem: open.** A primary pseudoperfect number is an m ≥ 2 with a set of primes P such that the sum of 1/p over P equals 1 − 1/m. Erdős 313 asks whether there are infinitely many. Eleven are known (OEIS A054377).

## The result

Lean proof (no native code) that there are at least 11 primary pseudoperfect numbers, in the formal-conjectures statement of Erdős 313 (upstream proves 8, the 8th with native code). The witnesses are OEIS A054377 terms, including the 38-digit term of Martins and Wang and the 61-digit term of Martins (2026). What is new is only the kernel-checked count. Erdős 313 remains open.

The eleven numbers: 2, 6, 42, 1806, 47058, 2214502422, 52495396602, 5998279018951962402, 8490421583559688410706771261086, 35979351189199316534587473905773572006, 2318487344461212044808266715505249967391337588451045543300838.

The statement is [`VibesCodeMath/Erdos313ElevenPrimaryPseudoperfect/Challenge.lean`](../VibesCodeMath/Erdos313ElevenPrimaryPseudoperfect/Challenge.lean): `11 ≤ Set.encard {n | Erdos313.IsPrimaryPseudoperfect n}`, the upstream `exists_at_least_eight_primary_pseudoperfect` with 8 raised to 11 and the definitions unchanged. `Solution.lean` is the proof, and `Verify.lean` restates the claim, checks it with only the standard axioms, and proves it equivalent to a second, separately written version (a `Finset` of at least 11 numbers instead of `Set.encard`).

## The idea

The hard part is showing that big numbers such as 54276895434139407247582854229 are prime without native code. A Lucas certificate does it: a number a whose powers reach every residue mod p, checked by a few modular powers, plus the prime factors of p − 1. To be sure no factor of p − 1 was left out, the kernel divides p − 1 by the listed primes until it reaches 1. Those factors get their own certificates in turn, down to primes small enough for `norm_num`. With the primes settled, each sum of reciprocals is one exact fraction identity. The kernel check takes seconds.

## Evidence outside Lean

- [`scripts/verify.py`](scripts/verify.py) factors each of the 11 numbers with sympy, checks every factor is prime twice (BPSW, and Miller-Rabin with 40 bases), and checks the sum of reciprocals exactly with fractions.
- [`scripts/certgen.py`](scripts/certgen.py) builds the Lucas certificates ([`scripts/certs.json`](scripts/certs.json)), and [`scripts/gen.py`](scripts/gen.py) with [`scripts/core.lean`](scripts/core.lean) generated the Lean proof from them.

`check.sh` rebuilds the Lean proof and runs `verify.py`.

## Prior work and freshness

- The numbers are from OEIS A054377 (Eric W. Weisstein). OEIS credits the 31-digit term to Pedro Martins and the 38-digit term to Pedro Martins and Han M. Wang (April 2026; see also Wang, arXiv:2605.21518). The 61-digit term, a second one with 10 prime factors, is by Pedro Martins (September 2026). Max Alekseyev showed there are no other terms below 10^24.
- formal-conjectures proves at least 8 (`exists_at_least_eight_primary_pseudoperfect`), with `native_decide` for the primality of 2217342227 and 1729101023519. tejasvi/native-trust gives kernel prime certificates for those primes, which makes that 8-term proof native-free; it still proves 8.
- erdosproblems.com lists 313 as open with 8 known. On 2026-11-30 we found no Lean proof of 9 or more.
