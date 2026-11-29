# Erdős 938: three consecutive powerful numbers in progression, counted to 10^19

**Status of the problem: open.** Erdős asked whether there are only finitely many runs of three consecutive powerful numbers n_k < n_{k+1} < n_{k+2} in arithmetic progression (n_{k+1} − n_k = n_{k+2} − n_{k+1}). A number is powerful when every prime factor appears at least squared. Nothing here proves anything about finiteness. This is a computer count.

## The result

There are exactly 346 progressions of three consecutive powerful numbers below 10^19 (62 below 10^17 and 152 below 10^18). The 10^14 count of 18 matches van Doorn, and the 10^15 and 10^16 counts (21 and 31) match counts posted on the Erdős problems forum. This was found by exhaustive enumeration with two independent programs, and the powerful-number counts match OEIS A118896. It is computer-assisted and not a proof; whether there are finitely many remains open.

| Below | Progressions | Powerful numbers (A118896) |
| --- | --- | --- |
| 10^8 | | 21,044 |
| 10^12 | 10 | 2,158,391 |
| 10^14 | 18 | 21,663,503 |
| 10^15 | 21 | 68,575,557 |
| 10^16 | 31 | 217,004,842 |
| 10^17 | 62 | 686,552,743 |
| 10^18 | 152 | 2,171,766,332 |
| 10^19 | 346 | 6,869,227,848 |

The full list is in [`logs/s938-1e19.log`](logs/s938-1e19.log), one line `AP a b c d=` per progression. The smallest is 1728, 1764, 1800.

## How it works

Every powerful number is a²b³ in exactly one way with b squarefree. So the powerful numbers can be listed directly instead of tested one by one: generate them a segment at a time, sort each segment, and scan neighbouring triples.

## Evidence

- [`scripts/s938seg.c`](scripts/s938seg.c) generates a²b³ (b squarefree) segment by segment and scans consecutive triples. [`scripts/s938.c`](scripts/s938.c) is the same idea without segments; the two agree on the full list to 10^16.
- [`scripts/second.cpp`](scripts/second.cpp) was written separately, without reading the first. It generates x²y³ for every y with no squarefree restriction, then sorts and removes repeats in each segment, and stitches the segments together. Its list to 10^19 ([`logs/second-1e19.txt`](logs/second-1e19.txt)) is identical to the first program's, line for line, and its powerful-number counts equal the first program's and OEIS A118896 at every bound in the table. Equal counts mean no powerful number was missed or counted twice.
- [`scripts/v938check.py`](scripts/v938check.py) checks every listed progression on its own: each member is powerful (trial division and a square test), and no powerful number lies strictly inside either gap (tested for every squarefree b). All 346 pass. Controls (a non-consecutive progression, a non-powerful member) fail as they should.
- [`scripts/b938.py`](scripts/b938.py) factors every number below 10^8 and agrees with the main program there.

`check.sh` reruns both enumerations to 10^14 (about 4 seconds) and requires the same 18 progressions as the logged list, and reruns `v938check.py` on the 10^16 list. To recheck all 346: `python3 erdos-938/scripts/v938check.py erdos-938/logs/s938-1e19.log 1e19` (about 2 minutes). The full enumeration to 10^19 takes hours: `cc -O2 -o s938seg scripts/s938seg.c -lm && ./s938seg 1e19 1e13`.

## Prior work and freshness

- The largest documented count we found is 18 below 10^14, in J. van Doorn, arXiv:2605.06697 (Table 1). Our counts match it.
- Counts of 21 below 10^15 and 31 below 10^16 were posted on the Erdős problems forum (26 Sep 2026); ours match. Smaller counts in public repositories (6 below 4·10^7, 10 below 10^12) match too.
- On 2026-11-29 we found no count at 10^17 or beyond: not on erdosproblems.com/938, arXiv, GitHub or the web. We found no OEIS sequence for these triples. So the counts at 10^17, 10^18 and 10^19 are new as far as we could find.
