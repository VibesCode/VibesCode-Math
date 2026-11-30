# Erdős 425 / OEIS A400464: ten new terms, a(65) to a(74)

**Status of the problem: open.** Erdős Problem 425 asks how large a set of integers in {1, …, n} can be when all products of two distinct elements are different. OEIS A400464 (Seiichi Manyama) lists the exact maximum a(n) and ends at a(64). Nothing here settles the asymptotic question.

## The result

A400464(65..74) = 32, 32, 33, 33, 33, 33, 34, 35, 36, 36 (largest subsets of {1..n} with distinct pairwise products; Erdős Problem 425), computed with three independent SAT/MaxSAT/CP solvers that agree. No proof certificate is recorded, so the upper bounds rest on solver agreement. Sequence by Seiichi Manyama.

| n | 65 | 66 | 67 | 68 | 69 | 70 | 71 | 72 | 73 | 74 |
|---|----|----|----|----|----|----|----|----|----|----|
| a(n) | 32 | 32 | 33 | 33 | 33 | 33 | 34 | 35 | 36 | 36 |

Each value has two halves. The lower bound is a set of that size, which anyone can check by hand: every set is in the logs. The upper bound says no larger set exists, and that rests on the solvers.

## The idea

Write one yes/no variable per number. Whenever two different pairs have the same product (ab = cd), all four numbers cannot be chosen together, which gives one clause. Then maximise the number of chosen variables. A prime p > n/2 meets no clause, since p·a = c·d forces c = p or d = p, so it can always be added. One program forces those primes in to make the search smaller. As a cross-check, a(p) = a(p − 1) + 1 for the primes 67, 71 and 73, which the table shows.

## Evidence

- [`scripts/cpsat.py`](scripts/cpsat.py) uses OR-tools CP-SAT with 4 workers. Every value comes back OPTIMAL, with the bound equal to the value: [`logs/cpsat-65-74.log`](logs/cpsat-65-74.log).
- [`scripts/maxsat.py`](scripts/maxsat.py) is a separately written MaxSAT model solved with RC2 (python-sat). It reproduces the published a(60..64) and gives the same a(65..74): [`logs/maxsat-60-74.log`](logs/maxsat-60-74.log).
- [`scripts/sat_cadical.py`](scripts/sat_cadical.py) is a third program, written without reading the other two. It uses its own clause set and a totalizer cardinality encoding, solved by CaDiCaL 1.9.5. For each n it finds a valid set of size a(n), and it reports that size a(n) + 1 is unsatisfiable: [`logs/sat-60-74.txt`](logs/sat-60-74.txt). Each n took from about 1 to 11 CPU hours.
- [`scripts/check_logs.py`](scripts/check_logs.py) uses only the Python standard library. It checks all 25 witness sets in the logs (inside {1..n}, the stated size, every product of two distinct elements different), checks that the three programs agree with the table, and checks the published a(60..64).

`check.sh` runs `check_logs.py`. The solvers themselves take hours and need OR-tools or python-sat, so they are not rerun on each check. Rerun one value with, for example, `python3 scripts/cpsat.py 65 65`.

**What this does not have:** none of the three solvers writes a proof log (such as DRAT), so the "no larger set" half is not independently certified. It rests on three differently built programs agreeing.

## Prior work and freshness

- OEIS A400464 (Seiichi Manyama, Oct 2026) gives a(1..64), and its b-file also ends at n = 64.
- The only public program we found working on the sequence is the repository manman4/OEIS_04. Its checkpoint has completed n ≤ 64.
- The problem page (erdosproblems.com/425) gives no values beyond n = 64.
- On 2026-11-30 we found no a(n) for n ≥ 65 on OEIS, GitHub or the web.

## Credits

The sequence and a(1..64) are by Seiichi Manyama (OEIS A400464). The problem is Erdős Problem 425 (erdosproblems.com/425).
