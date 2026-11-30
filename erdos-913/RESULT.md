# Erdős 913 / OEIS A359747: every n ≤ 10^16 with all exponents of n(n+1) distinct

**Status of the problem: open.** Erdős 913 asks whether there are infinitely many n such that all the exponents in the prime factorisation of n(n+1) are different. Those n form OEIS A359747. Nothing here proves anything about infinitely many. This is a complete list up to a bound.

## The result

There are exactly 2,099,547 numbers n ≤ 10^16 for which all exponents in the prime factorisation of n(n+1) are distinct (OEIS A359747). The first 1000 agree with the OEIS b-file. This was found by exhaustive computation with two independent programs; up to 10^14 it is also certified by a witness certificate and a separate checker. It is consistent with infinitely many terms but is not a proof, and Erdős 913 remains open.

| Up to | Terms |
| --- | --- |
| 3.2·10^7 | 1000 (the OEIS b-file) |
| 5·10^7 | 1,149 |
| 10^10 | 7,864 |
| 10^12 | 46,992 |
| 10^13 | 118,481 |
| 10^14 | 303,608 |
| 10^15 | 791,794 |
| 10^16 | 2,099,547 |

The full list, one line `index term` per term, is [`A359747-terms-to-1e16.txt.gz`](A359747-terms-to-1e16.txt.gz) (19 MB compressed). The largest term is 9999996006641791. The counts grow by a factor of about 2.6 per decade.

## The idea

If all exponents of n(n+1) are distinct, at most one prime can have exponent 1. Since n and n + 1 share no prime, one of them has no prime to the first power, so it is powerful. So instead of testing 10^16 numbers, it is enough to list the powerful numbers P (about 2·10^8 of them up to 10^16) and test n = P − 1 and n = P. This reduction is also noted in the OEIS entry.

## Evidence

- [`scripts/s913.c`](scripts/s913.c) lists the powerful numbers P = a²b³ with b squarefree and tests n = P − 1 and n = P by trial division up to the cube root, Miller–Rabin and a square test of what is left.
- [`scripts/second.cpp`](scripts/second.cpp) was written separately, without reading the first. It lists the powerful numbers as x²y³ over all y and removes repeats (217,004,842 up to 10^16, the value in OEIS A118896), then fully factorises n and n + 1 with deterministic Miller–Rabin and Pollard–Brent rho. Its list to 10^16 is identical to the first program's, line for line ([`logs/second-1e16-summary.txt`](logs/second-1e16-summary.txt)).
- [`scripts/b913.py`](scripts/b913.py) sieves every n to 2·10^6 and agrees.
- [`scripts/v913check.py`](scripts/v913check.py) fully factorises n and n + 1 for the last 500 terms and 3000 random terms (all good), and for 3000 random rejected neighbours of powerful numbers (none wrongly rejected).
- The first 1000 terms equal the OEIS b-file, included as [`oeis-b359747-first-1000.txt`](oeis-b359747-first-1000.txt) (from oeis.org/A359747, CC BY-SA 4.0).

`check.sh` reruns both programs to 10^10 (about 5 seconds), requires the same 7,864 terms as the start of the published list, compares the first 1000 with the b-file, and reruns the brute force to 2·10^6.

## Certificate to 10^14

[`certificate/c913-1e14.txt.gz`](certificate/c913-1e14.txt.gz) (47 MB, written by [`certificate/gen913.c`](certificate/gen913.c)) gives, for every n ≤ 10^14 next to a powerful number, either the full factorisation of n(n+1) with distinct exponents (a term) or two primes with equal exponents (not a term). [`certificate/chk913.c`](certificate/chk913.c) is a separate checker that shares no code with the searches. It enumerates the candidates itself, checks each factorisation by product, primality and distinct exponents, finds or rechecks the two primes for each rejection, and compares the terms with the published list. It passes: 43,327,005 candidates, 303,608 terms verified, 0 mismatches ([`certificate/chk913-1e14-output.txt`](certificate/chk913-1e14-output.txt)). To rerun: `gzip -dc certificate/c913-1e14.txt.gz > c913.txt && ./chk913 1e14 c913.txt <(gzip -dc A359747-terms-to-1e16.txt.gz)`. `check.sh` regenerates the certificate to 10^10 and runs the checker on it. Between 10^14 and 10^16 the list rests on the two programs.

## Prior work and freshness

- The OEIS b-file has 1000 terms, up to 32,327,407.
- [przchojecki/agentic-erdos](https://github.com/przchojecki/agentic-erdos) scanned to 5·10^7 and found 1149 terms; our count there is the same.
- On 2026-11-29 we found no longer list and no count past 5·10^7, on the problem page, the OEIS entry, arXiv, GitHub or the web, and no proof either way. One site labels 913 solved, but gives only a conditional argument.
