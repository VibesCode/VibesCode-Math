# Erdős 931: runs of consecutive integers whose products share their prime factors

**Status of the problem: open.** Erdős 931 asks about pairs of runs n1+1, …, n1+k1 and n2+1, …, n2+k2 with k1 ≥ k2 ≥ 3 and n1 + k1 ≤ n2 (the runs do not overlap) whose products have exactly the same set of prime factors. We follow the statement in formal-conjectures (`Erdos931.erdos_931`). Nothing here proves anything beyond the stated bounds. This is a complete table inside a box.

## The result

For 3 ≤ k2 ≤ k1 ≤ 12, n1 ≤ 10^7 and n1 + k1 ≤ n2 ≤ 1.1·10^8, there are exactly 257 pairs of runs (n1+1..n1+k1) and (n2+1..n2+k2) whose products have the same set of prime factors. All have n1 ≤ 2649, and the largest n2 is 893,023. The table was found by exhaustive search with two independent programs; it is not a proof, and Erdős 931 remains open. For (k1, k2) = (4, 3) the count of 26 agrees with a count posted on the Erdős problems forum (12 Mar 2026). The pairs a later reply listed as missing appear in our table once runs are written as starting at n+1.

Counts by (k1, k2): (3,3) 16; (4,3) 26, (4,4) 5; (5,3) 29, (5,4) 6, (5,5) 2; (6,3) 24, (6,4) 5, (6,5) 2; (7,3) 22, (7,4) 6, (7,5) 1; (8,3) 21, (8,4) 8; (9,3) 19, (9,4) 8; (10,3) 18, (10,4) 7; (11,3) 14, (11,4) 5; (12,3) 9, (12,4) 4; every other pair 0.

The largest n2 comes from k1 = 7, k2 = 3, n1 = 171: the runs 172..178 and 893024..893026 both have the primes 2, 3, 5, 7, 11, 29, 43, 59, 89, 173.

The full table: [`logs/t931-big.log`](logs/t931-big.log). A search ten times smaller in each direction (n1 ≤ 10^6, n2 ≤ 1.1·10^7) already finds all 257.

## The idea

Every prime of the second run must divide the first run, so every number in the second run has all its prime factors at most n1 + k1. That keeps the second run among smooth numbers and makes a hash of the prime set a quick filter.

## Evidence

- [`scripts/t931.c`](scripts/t931.c) hashes the prime set of each sliding window (a random 64-bit value per prime, summed over the primes present) and rechecks every hash match exactly.
- [`scripts/t931b.c`](scripts/t931b.c) rebuilds each window's sorted prime list from scratch, with a different hash: [`logs/t931b-big.log`](logs/t931b-big.log), the same 257.
- [`scripts/second.cpp`](scripts/second.cpp) was written separately, without reading the other two. It uses a smallest-prime-factor sieve, a per-prime count over each window, and an XOR hash; it sorts all first-run windows into a table, looks up every second-run window, and rechecks every hit by trial division. Over the full box it finds the same 257 pairs ([`logs/second-full-box.txt`](logs/second-full-box.txt)), and every hash hit was genuine.
- [`scripts/v931.py`](scripts/v931.py) is a plain Python check to 3·10^5 ([`logs/v931-3e5.log`](logs/v931-3e5.log)).

`check.sh` reruns `second.cpp` and `t931b.c` with n1 ≤ 3000 and n2 ≤ 10^6, a box that holds all 257 pairs, and requires exactly the logged table from each.

## Prior work and freshness

- The problem page (erdosproblems.com/931) gives examples but no table or range.
- A forum post (12 Mar 2026) gave 26 pairs for (4, 3); ours agree. A public repository lists 8 pairs for (3, 3) with no range stated; they are in our table.
- On 2026-11-29 we found no table of this extent, on the problem page, arXiv, GitHub or the web.
