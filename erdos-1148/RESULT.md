# Erdős 1148: every n up to one million, with the exact list of exceptions, checked in Lean

**Status of the problem: solved for large n, with no explicit bound.** Erdős 1148 asks whether every large n can be written as n = x² + y² − z² with x², y², z² ≤ n. Chojecki proved that every large enough n can ("Bounded Representations by x²+y²−z²", arXiv:2603.18087, 2026), and that proof has been formalised in Lean (plby/lean-proofs, tempest2023/erdos-1148), but with no explicit threshold. So it is still not known from those proofs which n are the last exceptions.

## The result

Lean proof (no native code): for every n ≤ 1,000,000, n can be written as x² + y² − z² with x², y², z² ≤ n unless n is one of the 77 numbers of OEIS A390380, the largest being 6563. Chojecki proved that every large n can be written this way, and plby/lean-proofs formalised that, with an unstated bound. What is new here is the exact list checked by the Lean kernel up to one million.

The 77 exceptions: 3, 6, 11, 15, 22, 27, 35, 38, 42, 55, 59, 66, 78, 83, 87, 95, 110, 118, 123, 131, 143, 150, 187, 210, 222, 227, 255, 262, 266, 278, 299, 303, 323, 326, 395, 402, 447, 483, 502, 551, 563, 590, 618, 635, 678, 735, 755, 838, 843, 867, 902, 930, 942, 1003, 1007, 1034, 1091, 1162, 1190, 1295, 1326, 1482, 1523, 1770, 1790, 2067, 2103, 2407, 2483, 2598, 2782, 3422, 3495, 4686, 5447, 5727, 6563.

The statement is [`VibesCodeMath/Erdos1148Exceptions/Challenge.lean`](../VibesCodeMath/Erdos1148Exceptions/Challenge.lean), using the formal-conjectures definition `Erdos1148.Erdos1148Prop` unchanged. `Solution.lean` is the proof, and `Verify.lean` restates the claim, checks it with only the standard axioms, and checks equivalence with a second, separately written version in ℤ (truncated subtraction in ℕ only matters for n = 0, which is representable as 0 + 0 − 0).

## The idea

Store a set of numbers as the bits of one natural number. The squares are one number; the sums of two squares are an OR of shifted copies of it; and x² + y² − z² is an OR of right shifts of that. Then "every n in this block is representable" is a single AND, checked by the kernel, and each of the 77 exceptions needs one line showing no representation. 87 blocks cover the representable numbers, and a chain glues them to the whole range [0, 10^6]. The kernel check takes about 10 seconds but needs about 9 GB of memory. No `native_decide` is used.

## Evidence outside Lean

- [`scripts/ex.c`](scripts/ex.c) searches directly and finds the same 77 numbers up to 10^6.
- [`scripts/divisor.py`](scripts/divisor.py) uses the divisor method (as in the OEIS PARI program): n − x² = (y − z)(y + z). It agrees.
- [`scripts/second.c`](scripts/second.c), written separately, stores for each m ≤ 2·10^6 the least possible max(x, y) over all ways of writing m = x² + y², then tests n + z². It finds exactly the 77.
- [`scripts/gen.py`](scripts/gen.py) and [`scripts/blocks.py`](scripts/blocks.py) generated the Lean proof.

`check.sh` rebuilds the Lean proof and runs the three programs to 10^5.

## Prior work and freshness

- Chojecki, arXiv:2603.18087 (March 2026), proved the problem for all large n (credited on erdosproblems.com to Chojecki and GPT-5.4 Pro). Lean formalisations of that proof, with no explicit bound: plby/lean-proofs and tempest2023/erdos-1148.
- OEIS A390380 (Emmanuel Osalotioman Osazuwa, January 2026; PARI program by Andrew Howroyd) lists the 77 numbers and conjectures that 6563 is the largest. This result does not prove that; it covers n ≤ 10^6 only.
- formal-conjectures proves that 6563 is an exception with `decide +native`, and a repository by Solarys431 uses native code too and lists a kernel-only proof as future work. formal-conjectures pull request 8327 is about a different variant (n + 2√n).
- On 2026-11-30 we found no kernel-checked exception list or range, and no explicit bound. We could not read the contents of DATAWALET/erdos-1148-elementary.
