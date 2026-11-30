# Oxley's circuit–cocircuit intersection conjecture fails at k = 16, 20, 24, and for infinitely many k

**Status of the conjecture: refuted at k = 12 by Fu (2026).** Oxley conjectured that if a matroid M has a circuit and a cocircuit meeting in exactly k elements, with k ≥ 4, then it also has a circuit and a cocircuit meeting in exactly k − 2 elements (stated as Conjecture 1.1 in Fu, arXiv:2610.06033). Shin proved it for k ≤ 6 (arXiv:2111.02605) and k = 7 (arXiv:2308.02859). Houshan Fu disproved it at k = 12, with the binary matroid of the extended Golay code.

## The result

Fu's Golay-code argument (arXiv 2610.06033) extends to every doubly-even self-dual binary code with minimum distance at least 8, so Oxley's circuit–cocircuit intersection conjecture also fails at k = 16, 20, 24 (checked by computer) and, by the square-root bound for QR codes, for infinitely many k.

**Who did what.** Kingan and Lemos (Graphs Combin. 22 (2006) 471–480) already used self-dual binary codes in studying this conjecture. Houshan Fu found the k = 12 counterexample with the extended Golay code (2026). What is new here is the lemma below for doubly-even self-dual codes with minimum distance at least 8, the cases k = 16, 20 and 24, and the infinite family.

**The 2006 paper.** We could not read the full text of Kingan and Lemos (2006), which is closed access. Its abstract, Fu's paper and Shin's two papers describe it as proving a stronger form for regular matroids and showing that the stronger form fails for binary matroids (Oxley's rank-9 example). None of them says it disproves the conjecture itself. Oxley's *Matroid Theory* (2nd ed., 2011) and Shin (2021, 2023) still treat the conjecture as open after 2006, so the paper did not refute it. We infer, but have not checked, that it does not contain the cases here.

## The lemma

Let C be a doubly-even self-dual binary code of length n with minimum distance d ≥ 8 (doubly even: every weight is a multiple of 4), and let M be the binary matroid of a generator matrix of C.

- Since C is its own dual, M is identically self-dual: its circuits and its cocircuits are the same sets, the supports of the minimal nonzero codewords. Let k be the largest weight of a minimal codeword. A circuit of size k meets itself, as a cocircuit, in k elements, and k ≥ d ≥ 8.
- **No intersection of size k − 2.** Suppose minimal codewords C and D meet in k − 2 elements.
  - If C = D, then C has weight k − 2 ≡ 2 (mod 4), which a doubly-even code cannot have.
  - If C ≠ D, then C + D is a nonzero codeword of weight |C| + |D| − 2(k − 2) ≤ 4 < d, which is impossible.
- So the conjecture fails at this k. ∎

**Finding k.** A minimal codeword of a code of length n and dimension n/2 has weight at most n/2 + 1. When n is a multiple of 8, that bound and double evenness give at most n/2, so a minimal codeword of weight n/2 makes k = n/2 exactly.

**Infinitely many k.** For every prime p ≡ −1 (mod 8), the extended quadratic residue code of length p + 1 is doubly-even and self-dual, and the square-root bound gives d ≥ √p. Since k ≥ d, k grows without bound over these primes, and by Dirichlet's theorem there are infinitely many of them. This step uses standard coding theory, not our computation.

## The cases checked by computer

| k | code | n | d | files |
| --- | --- | --- | --- | --- |
| 12 | extended Golay code (Fu's case, reproduced) | 24 | 8 | `codes/golay.txt` |
| 16 | Reed–Muller code RM(2, 5) | 32 | 8 | `codes/rm25.txt` |
| 16 | extended QR code of length 32 | 32 | 8 | `codes/qr31.txt` |
| 20 | a double-circulant [40, 20, 8] code | 40 | 8 | `codes/dc40.txt` (found by `scripts/dc.py`) |
| 24 | extended QR code of length 48 | 48 | 12 | `codes/qr47.txt` |

For each code, three separately written programs check the certificate:

- [`scripts/verify.py`](scripts/verify.py) (pure Python) checks that the code is doubly-even and self-dual of dimension n/2, that d ≥ 8 by listing every codeword, and that an explicit codeword of weight n/2 is minimal. With the lemma, that proves the case.
- [`second-check/mine.py`](second-check/mine.py), written separately with numpy, checks the same facts. [`second-check/myqr.py`](second-check/myqr.py) builds the two QR codes from scratch and gets the same weights, so the labels are right. Outputs: [`outsmall.txt`](second-check/outsmall.txt), [`out48.txt`](second-check/out48.txt).
- [`scripts/spec.c`](scripts/spec.c) lists every intersection size of a circuit with a cocircuit, over all pairs. For the length-48 code it uses the symmetry group PSL(2, 47) to cut down the first circuit, after checking that the generators really are symmetries. The length-48 code gives {0, 2, 4, …, 20, 24}: 22 is missing. Logs are in [`logs/`](logs/).

**A control.** The [22, 11, 6] shortened Golay code (`codes/g22.txt`) is not doubly even, so the lemma does not apply. Its sizes are {0, 2, 4, 6, 8, 10}, with no gap. This shows the doubly-even condition matters.

`check.sh` runs `verify.py` on all five codes and `spec.c` on the codes of length 24 and 32 and on the control.

## Prior work and freshness

- Houshan Fu, "A counterexample to the circuit-cocircuit intersection conjecture", arXiv:2610.06033 (October 2026): the k = 12 case, with the Golay-code argument that the lemma here extends. 77ig/oxley-golay-disproof formalises k = 12 in Lean. MathWorld lists the conjecture as refuted, citing k = 12 only.
- Jaeho Shin, arXiv:2111.02605 and arXiv:2308.02859: the conjecture holds for k ≤ 7.
- Kingan and Lemos (2006): used self-dual binary codes on this conjecture; closed access, not read in full (see "The 2006 paper" above).
- On 2026-11-30 we found no statement that the conjecture fails at any k other than 12, or for infinitely many k.

Still open: k ≡ 2 (mod 4), such as 10 and 14, and odd k.
