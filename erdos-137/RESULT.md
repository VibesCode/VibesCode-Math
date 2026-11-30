# Erdős 137, k = 4 and 5: no powerful product of 4 or 5 consecutive integers below 10^18

**Status of the problem: open.** Erdős asked whether, for k ≥ 3, a product of k consecutive positive integers can ever be powerful (every prime factor appearing at least squared). Nothing here proves anything for all n. This is a computer search.

## The result

No product of 4 or 5 consecutive positive integers with largest factor at most 10^18 is powerful. Up to 10^18, the only run of four consecutive integers in which every prime ≥ 5 appears at least squared is 1, 2, 3, 4. This was found by exhaustive computer search with two independent programs, and it is now also certified: a witness certificate passes a separate checker that shares no code with the searches. It is not a proof; Erdős 137 remains open. A search for k = 3 was done by others ([twinkevangelism/erdos-137-formal-search](https://github.com/twinkevangelism/erdos-137-formal-search)).

## The idea

A prime p ≥ 5 divides at most one of any 5 consecutive integers. So if the product of 4 or 5 consecutive integers is powerful, every one of them has each prime ≥ 5 at least squared: once its 2s and 3s are removed, what is left is powerful. Call such numbers {2,3}-powerful. A solution needs a run of at least 4 consecutive {2,3}-powerful numbers.

Up to 10^18 there is only one such run, 1, 2, 3, 4, and its product 24 = 2³·3 is not powerful. Any run of 5 starting at 1 contains 5. So the obstruction is not the exponents of 2 and 3: the runs themselves do not exist. There is also one run of length 3 (48, 49, 50) and 76 runs of length 2.

## Evidence

- [`scripts/s137.c`](scripts/s137.c) lists every powerful number up to 10^18 that is prime to 6 (among any 4 consecutive integers one is prime to 6, and it must be powerful outright), about 448.7 million of them, and tests the neighbours for being {2,3}-powerful by trial division and a square test. It ran in 3 slices: [`logs/s137-1e18.log`](logs/s137-1e18.log).
- [`scripts/second.cpp`](scripts/second.cpp) was written separately, without reading the first. It builds every 2^a·3^b·x²·y³ with gcd(xy, 6) = 1 up to 10^18 segment by segment, sorts and removes repeats, and reports every run of 3 or more: [`logs/second-1e18.txt`](logs/second-1e18.txt). It finds 3,623,372,739 {2,3}-powerful numbers and the runs above.
- [`scripts/s137b.c`](scripts/s137b.c), a third program with no factoring, builds the sorted list of {2,3}-powerful numbers directly. To 10^16 it counts 362,076,381, the same as the second program, and finds only the run 1..4.
- [`scripts/b137.py`](scripts/b137.py) factors every number to a small bound and agrees on runs of length 2 to 5.

`check.sh` reruns all three C/C++ programs to 10^12 (about 2 seconds) and the brute force to 10^5, and requires the same counts and runs.

## Certificate

[`certificate/gen137.c`](certificate/gen137.c) writes a witness certificate: for every window of 4 or 5 consecutive integers below 10^18 that contains a powerful number prime to 6, it names a member and a prime p ≥ 5 that divides it exactly once (so the product is not powerful). The one exception, 1..4, is listed and its product factored. [`certificate/chk137.c`](certificate/chk137.c) is a separate checker that shares no code with the searches. It enumerates the candidates itself, checks primes p ≤ 1000 directly, and rechecks larger stored primes by Miller–Rabin and divisibility. On the full certificate it passes: 448,678,561 candidates, 4,038,107,042 windows, 25,150,089 stored witnesses, 0 uncovered ([`certificate/chk137-1e18-output.txt`](certificate/chk137-1e18-output.txt)). It was rerun separately with the same result, and damaged certificates fail.

The full certificate is 298 MB compressed, too large to keep in this repository. It regenerates with `gen137.c` (`./gen137 1e18 > c137.txt`), and its sha256 as checked is in [`certificate/c137-1e18.sha256`](certificate/c137-1e18.sha256). `check.sh` regenerates the certificate to 10^12 and runs the checker on it.

## Prior work and freshness

- k = 3: an exhaustive search with largest factor up to 2^64 − 1 by [twinkevangelism/erdos-137-formal-search](https://github.com/twinkevangelism/erdos-137-formal-search). That repository also mentions an earlier search over all lengths whose range we could not read.
- Conditional results: under the abc conjecture there are only finitely many solutions for each k (comments on the Erdős problems forum, June 2026; Lean work in [scottdhughes/erdos137](https://github.com/scottdhughes/erdos137)). These are not searches and not unconditional.
- On 2026-11-29 we found no search for k = 4 or 5 at any range, and no proof for those k.
