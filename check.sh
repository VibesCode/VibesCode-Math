#!/usr/bin/env bash
# Reruns every check: the Lean proof (lake build) and the computations. Needs elan, a C compiler and Python 3.
set -euo pipefail
cd "$(dirname "$0")"; T="$(mktemp -d)"
echo "== Lean: lake build =="
[ -n "${SKIP_CACHE:-}" ] || lake exe cache get >/dev/null 2>&1 || echo "(Mathlib cache not reachable; building from source, which is slow)"
out=$(lake build 2>&1) || { echo "$out" | grep -E "error" ; exit 1; }
echo "$out" | grep -q "'target_check' depends on axioms: \[propext, Classical.choice, Quot.sound\]" \
  && echo "Lean proof: ok, standard axioms only" || { echo "unexpected axioms"; exit 1; }
echo "$out" | grep -q "'a245212_target_check' depends on axioms: \[propext, Classical.choice, Quot.sound\]" \
  && echo "A245212 proof: ok, standard axioms only" || { echo "A245212: unexpected axioms"; exit 1; }
for t in a135508_family_check a135508_bounded_check; do
  echo "$out" | grep -q "'$t' depends on axioms: \[propext, Classical.choice, Quot.sound\]" \
    && echo "A135508 ($t): ok, standard axioms only" || { echo "A135508 $t: unexpected axioms"; exit 1; }
done
for t in erdos707_even_order_check erdos707_order_div_two_or_three_check; do
  echo "$out" | grep -q "'$t' depends on axioms: \[propext, Classical.choice, Quot.sound\]" \
    && echo "Erdős 707 ($t): ok, standard axioms only" || { echo "Erdős 707 $t: unexpected axioms"; exit 1; }
done
for t in erdos686_rows_of_four_check Erdos686RowsOfFour.second_translation_holds van_voorhis_recurrence_check SortNet.bounds_from_s11 SortNet.unconditional_small a120121_bound_check huber_s16_ge_check huber_s17_ge_check huber_s18_ge_check a379397_bound_check a066494_reduction_check crystal_reduction_check CrystalUniqueness.crystal_iff_chain CrystalUniqueness.crystal_iff_pell CrystalUniqueness.crystal_k_determines CrystalUniqueness.x_strictMono CrystalUniqueness.nn_strictMonoOn; do
  echo "$out" | grep -q "'$t' depends on axioms: \[propext, Classical.choice, Quot.sound\]" \
    && echo "$t: ok, standard axioms only" || { echo "$t: unexpected axioms"; exit 1; }
done
python3 oeis-a135508/scripts/fidelity.py | diff -q - oeis-a135508/scripts/fidelity.out >/dev/null && echo "A135508 definition check: ok" || { echo "A135508 definition check FAILED"; exit 1; }
python3 oeis-a245212/scripts/fidelity.py | diff -q - oeis-a245212/scripts/fidelity.out >/dev/null && echo "A245212 definition check: ok" || { echo "A245212 definition check FAILED"; exit 1; }
echo "== Definitions match Ono's paper =="
python3 tan-arctan-explicit/scripts/fidelity.py | diff -q - tan-arctan-explicit/scripts/fidelity.out >/dev/null \
  && echo "fidelity: A_n, B_n reproduce Ono's Table 1 and Remark 3.3" || { echo "fidelity FAILED"; exit 1; }
echo "== tan(arctan 1 + ... + arctan n), 5 <= n <= 10^6 =="
cc -O2 -o "$T/tancheck" tan-arctan-sum/check/tancheck.c -lm
got=$("$T/tancheck" 1000000 2>&1 | grep "^N="); want=$(grep '^N=' tan-arctan-sum/check/run_1e6.log)
[ "$got" = "$want" ] && echo "n <= 10^6: ok ($got)" || { echo "MISMATCH: $got vs $want"; exit 1; }
echo "== A379397-A379400: counts to 100,000; A066494/A066516: terms to 10^6 =="
cc -O2 -o "$T/dp2" oeis-a379397/scripts/dp2.c
"$T/dp2" 100000 40 | diff -q - oeis-a379397/scripts/dp2-100000.log >/dev/null && echo "A379397-A379400 count to 100,000: ok" || { echo "A379397 count MISMATCH"; exit 1; }
cc -O2 -o "$T/check_b" oeis-a066494/scripts/check_b.c -lm
"$T/check_b" 1000000 2>&1 | diff -q - oeis-a066494/scripts/check_b-1e6.log >/dev/null && echo "A066494/A066516 to 10^6: ok" || { echo "A066494 MISMATCH"; exit 1; }
python3 oeis-a120121/scripts/enum_exact.py | grep "^A12012" | diff -q - <(grep "^A12012" oeis-a120121/scripts/enum_exact.log) >/dev/null && echo "A120121-A120123 exhaustive search: ok" || { echo "A120121 MISMATCH"; exit 1; }
cq=$(python3 oeis-a058627/scripts/cq_exact.py); echo "$cq" | grep -q "C < 8.2586: True" && echo "A058627 constant C < 8.2586: ok" || { echo "A058627 constant FAILED"; exit 1; }
g++ -O2 -o "$T/a058627" oeis-a058627/scripts/a058627.cpp && "$T/a058627" 1 8 oeis-a058627/scripts/q41.txt 2>&1 | grep "^k=" | diff -q - <(head -8 oeis-a058627/scripts/run_1_22.log) >/dev/null && echo "A058627 search k <= 8: ok" || { echo "A058627 search MISMATCH"; exit 1; }
ca=$(python3 covering-array-ca179/scripts/check_ca.py covering-array-ca179/CA_179_3_39_4.txt 179 3 39 4); echo "$ca" | grep -q "^COVERING ARRAY OK" && (cd covering-array-ca179 && sha256sum -c --quiet CA_179_3_39_4.txt.sha256) && echo "CA(179;3,39,4): all 9139 column triples covered, hash ok" || { echo "CA(179;3,39,4) check FAILED"; exit 1; }
head -n 178 covering-array-ca179/CA_179_3_39_4.txt > "$T/ca178.txt"; python3 covering-array-ca179/scripts/check_ca.py "$T/ca178.txt" 178 3 39 4 | grep -q "^NOT A COVERING ARRAY" && echo "CA negative control (last row deleted): correctly rejected" || { echo "CA negative control FAILED"; exit 1; }
ca2=$(python3 covering-array-ca216/scripts/check_ca.py covering-array-ca216/CA_216_3_11_5.txt 216 3 11 5); echo "$ca2" | grep -q "^COVERING ARRAY OK" && (cd covering-array-ca216 && sha256sum -c --quiet CA_216_3_11_5.txt.sha256) && echo "CA(216;3,11,5): all 165 column triples covered, hash ok" || { echo "CA(216;3,11,5) check FAILED"; exit 1; }
head -n 215 covering-array-ca216/CA_216_3_11_5.txt > "$T/ca215.txt"; python3 covering-array-ca216/scripts/check_ca.py "$T/ca215.txt" 215 3 11 5 | grep -q "^NOT A COVERING ARRAY" && echo "CA(216) negative control (last row deleted): correctly rejected" || { echo "CA(216) negative control FAILED"; exit 1; }
python3 oeis-a226472/scripts/verify.py | grep -q "^ALL OK" && echo "A226472: the 13 terms are exact squares; brute force below 2*10^6 agrees" || { echo "A226472 verify FAILED"; exit 1; }
cc -O2 -o "$T/xs" oeis-a226472/scripts/xs.c -lm && cc -O2 -o "$T/xs2" oeis-a226472/scripts/xs2.c -lm
for p in xs xs2; do h=$("$T/$p" 0 100000000 | grep -o "n=[0-9]*" | tr '\n' ' '); [ "$h" = "n=0 n=1 n=6 n=8 n=4086 n=24136 n=162297 n=7868054 n=29792904 " ] && echo "A226472 scan $p over [0, 10^8): ok" || { echo "A226472 scan $p MISMATCH: $h"; exit 1; }; done
python3 oeis-a073614/scripts/verify.py | grep -q "^ALL OK" && echo "A073614: a(23) and a(24) arithmetic exact, p prime" || { echo "A073614 verify FAILED"; exit 1; }
cc -O2 -o "$T/seg2" oeis-a073614/scripts/seg2.c && h=$("$T/seg2" 0 200000000 0 | tr '\n' ' ') && [ "$h" = "hit m=150 p=863 hit m=1274 p=10399 hit m=7776 p=79349 hit m=37631 p=449083 hit m=96625 p=1252259 hit m=1436778 p=22806361 hit m=1617173 p=25874767 hit m=8751645 p=155793619 END hi=200000000 pi=11078937 " ] && echo "A073614 sieve scan to 2*10^8: ok (known terms, pi(2*10^8) = 11078937)" || { echo "A073614 sieve scan MISMATCH"; exit 1; }
cc -O2 -o "$T/seg3" oeis-a073614/scripts/seg3.c && h=$("$T/seg3" 100000000 200000000 5761455 | tr '\n' ' ') && [ "$h" = "hit m=8751645 p=155793619 END hi=200000000 pi=11078937 " ] && echo "A073614 seg3 scan (10^8, 2*10^8] from pi(10^8): ok" || { echo "A073614 seg3 scan MISMATCH"; exit 1; }
python3 erdos-261/scripts/verify_small.py 300 | grep -q "^ALL OK" && echo "Erdős 261(ii): exact representations for n <= 300: ok" || { echo "Erdős 261 small check FAILED"; exit 1; }
cc -O2 -o "$T/e261mine" erdos-261/scripts/mine.c && e1=$("$T/e261mine" 2 10000) && echo "$e1" | grep -q "^range \[2,10000\] all ok" && ! echo "$e1" | grep -q "^FAIL" && echo "Erdős 261(ii) mine.c, n <= 10^4: ok" || { echo "Erdős 261 mine.c FAILED"; exit 1; }
cc -O2 -o "$T/e261" erdos-261/scripts/e261.c && e2=$("$T/e261" 2 10000 1000000) && echo "$e2" | grep -q "nohit 0$" && echo "Erdős 261(ii) e261.c, n <= 10^4: ok" || { echo "Erdős 261 e261.c FAILED"; exit 1; }
python3 oeis-a392801/scripts/verify.py | grep -q "^ALL OK" && echo "A392801/A262783: a(14) exact by the Moebius formula" || { echo "A392801 verify FAILED"; exit 1; }
for p in sq1 sq2 sqscan; do cc -O2 -o "$T/$p" oeis-a392801/scripts/$p.c -lm && o=$("$T/$p" 0 100000000 0 0) && h=$(echo "$o" | grep -i "^hit" | grep -o "k=[0-9]*" | tr '\n' ' ') && [ "$h" = "k=1 k=14 k=87 k=204 k=215 k=2771 k=3514 k=4224 k=4933 k=63269 k=219430 " ] && echo "A392801 scan $p, x <= 10^8: ok" || { echo "A392801 scan $p MISMATCH"; exit 1; }; done
python3 oeis-a224241/scripts/verify.py | grep -q "^ALL OK" && echo "A224241: the 13 terms are exact; brute force below 2*10^6 agrees" || { echo "A224241 verify FAILED"; exit 1; }
for p in x2 x2b xsq2; do cc -O2 -pthread -o "$T/$p" oeis-a224241/scripts/$p.c -lm && o=$("$T/$p" 0 20000000 2) && h=$(echo "$o" | grep -i "^hit" | grep -o "k=[0-9]*" | sort -t= -k2 -n | tr '\n' ' ') && [ "$h" = "k=0 k=3 k=130456 k=342096 k=1226720 " ] && echo "$o" | grep -q "^END" && echo "A224241 scan $p over [0, 2*10^7): ok" || { echo "A224241 scan $p MISMATCH"; exit 1; }; done
python3 sun-p-2x-k2y/scripts/verify.py sun-p-2x-k2y/k47_exceptions_below_1e10.txt | grep -q "^ALL OK" && echo "Sun k = 47: the 143 listed N are exceptions, all divisible by 1365" || { echo "Sun k=47 verify FAILED"; exit 1; }
cc -O2 -pthread -o "$T/sun" sun-p-2x-k2y/scripts/sun.c -lm && h=$("$T/sun" 30000000 2 47 51 | grep "^EXC" | sort | tr '\n' ' ') && [ "$h" = "EXC k=47 N=22537515 EXC k=51 N=353 " ] && echo "Sun scan sun.c, k = 47, 51 below 3*10^7: ok" || { echo "Sun scan sun.c MISMATCH"; exit 1; }
cc -O2 -fopenmp -o "$T/sunmk" sun-p-2x-k2y/scripts/sun_multik.c && h=$("$T/sunmk" 47,51 0 0 30000000 2 2>/dev/null | grep "^NOREP" | tr '\n' ' ') && [ "$h" = "NOREP k=47 22537515 NOREP k=51 353 " ] && echo "Sun scan sun_multik.c, k = 47, 51 below 3*10^7: ok" || { echo "Sun scan sun_multik.c MISMATCH"; exit 1; }
python3 oeis-prime-index-sums/scripts/verify.py | grep -q "^ALL OK" && echo "A263546, A153022, A263076: brute force over 10^6 primes and A153022 residues: ok" || { echo "prime-index sums verify FAILED"; exit 1; }
pnorm(){ grep -E "^(A263546|A153022|A263076) " | sed -E 's/ (k|j|n)=/ i=/' | awk '{print $1,$2}' | sort; }
pexp=$(grep -v "^#" oeis-prime-index-sums/logs/expected-below-2e8.txt)
cc -O2 -pthread -o "$T/both" oeis-prime-index-sums/scripts/both.c -lm && cc -O2 -o "$T/pe2" oeis-prime-index-sums/scripts/e2.c -lm && cc -O2 -o "$T/pe3" oeis-prime-index-sums/scripts/e3.c -lm && h1=$("$T/both" 200000000 50000000 2 | pnorm) && h2=$( { "$T/pe2" 1 0 200000000 0 0 0 0 0 0; "$T/pe3" 0 200000000 0 0; } | pnorm) && [ "$h1" = "$pexp" ] && [ "$h2" = "$pexp" ] && echo "A263546, A153022, A263076 scans both.c and e2.c/e3.c, p <= 2*10^8: ok" || { echo "prime-index sums scan MISMATCH"; exit 1; }
e1=$(cd erdos-686-677/scripts/cf && python3 control3.py) && [ "$e1" = "planted 300 found 300 missed []" ] && echo "Erdős 686/677 continued-fraction search finds 300 of 300 planted solutions: ok" || { echo "Erdős 686 cf control FAILED"; exit 1; }
e2=$(cd erdos-686-677/scripts/walk && python3 second_control.py | tr '\n' ' ') && [ "$e2" = "second program planted: 200 found 200 brute vs walk k=3..6 N=2..40 n<=3000: sols 12 mismatch 0 " ] && echo "Erdős 686/677 Stern-Brocot walk: 200 of 200 planted, agrees with brute force: ok" || { echo "Erdős 686 walk control FAILED"; exit 1; }
e3=$(cd erdos-686-677/scripts/third && python3 mine.py 686 4 3 50 300) && echo "$e3" | grep -q "solutions(m>=n+k) \[\]; overlapping m<n+k \[(0, 1)\]" && e4=$(cd erdos-686-677/scripts/third && python3 mine677.py 7) && echo "$e4" | grep -q "equal-lcm \[\], direct n<=1000 \[\]" && echo "Erdős 686 (N=4, k=3, X <= 10^50) and 677 (k=7, X <= 10^100) with the third program: ok" || { echo "Erdős 686/677 third program FAILED"; exit 1; }
r4=$(python3 erdos-686-rows-of-four/scripts/check.py 2000) && echo "$r4" | grep -q "n <= 2000: 0 solutions" && echo "Erdős 686 rows of four: no square 4..81 for n <= 2000, controls found: ok" || { echo "Erdős 686 rows of four check FAILED"; exit 1; }
cc -O2 -o "$T/s938seg" erdos-938/scripts/s938seg.c -lm && g++ -O2 -pthread -o "$T/p938" erdos-938/scripts/second.cpp && w938=$(grep "^AP" erdos-938/logs/s938-1e19.log | awk '$2<=1e14') && a938=$("$T/s938seg" 1e14 1e10 | grep "^AP") && b938=$("$T/p938" 100000000000000 | grep "^AP" | sort -n -k2) && [ "$a938" = "$w938" ] && [ "$b938" = "$w938" ] && [ "$(echo "$w938" | wc -l)" = 18 ] && echo "Erdős 938: both enumerations give the same 18 progressions below 10^14: ok" || { echo "Erdős 938 enumeration MISMATCH"; exit 1; }
diff -q <(grep "^AP" erdos-938/logs/s938-1e19.log) <(grep "^AP" erdos-938/logs/second-1e19.txt | sort -n -k2) >/dev/null && v938=$(python3 erdos-938/scripts/v938check.py erdos-938/logs/s938-1e16.log 1e16) && echo "$v938" | grep -q "checked 31 failed 0" && echo "Erdős 938: the two 10^19 lists are identical (346); the 31 below 10^16 recheck exactly: ok" || { echo "Erdős 938 list check FAILED"; exit 1; }
cc -O2 -o "$T/s137" erdos-137/scripts/s137.c -lm && cc -O2 -o "$T/s137b" erdos-137/scripts/s137b.c -lm && g++ -O2 -pthread -o "$T/p137" erdos-137/scripts/second.cpp && r1=$("$T/s137" 1e12 4 | tail -1) && r2=$("$T/s137" 1e12 5 | tail -1) && r3=$("$T/s137b" 1e12 | tail -1) && r4=$("$T/p137" 1000000000000 | tr '\n' ' ') && [ "$r1" = "X=1e12 powerful-coprime-to-6 candidates=447399 windows of {2,3}-powerful=1 solutions=0" ] && [ "$r2" = "X=1e12 powerful-coprime-to-6 candidates=447399 windows of {2,3}-powerful=0 solutions=0" ] && [ "$r3" = "X=1e12 {2,3}-powerful=3603039 runs=1" ] && [ "$r4" = "RUN start=1 len=4 RUN start=48 len=3 LIM=1000000000000 count23powerful=3603039 runs_len2=47 runs_len>=3=2 " ] && b137=$(python3 erdos-137/scripts/b137.py 100000) && echo "$b137" | grep -q "k 4 windows 1 powerful products 0" && echo "Erdős 137 (k = 4, 5): three programs to 10^12 and brute force to 10^5: ok" || { echo "Erdős 137 MISMATCH"; exit 1; }
g++ -O2 -o "$T/g931" erdos-931/scripts/second.cpp && cc -O2 -o "$T/t931b" erdos-931/scripts/t931b.c -lm && a931=$("$T/g931" 3000 1000000 12 | grep "^SOL" | sort) && [ "$a931" = "$(grep "^SOL" erdos-931/logs/second-full-box.txt | sort)" ] && b931=$("$T/t931b" 12 3000 1000000 | grep "^SOL" | sort) && [ "$b931" = "$(grep "^SOL" erdos-931/logs/t931b-big.log | sort)" ] && [ "$(echo "$a931" | wc -l)" = 257 ] && [ "$(grep -c "^SOL" erdos-931/logs/t931-big.log)" = 257 ] && echo "Erdős 931: two programs reproduce the full table of 257 pairs: ok" || { echo "Erdős 931 MISMATCH"; exit 1; }
cc -O2 -o "$T/s913" erdos-913/scripts/s913.c -lm && g++ -O2 -o "$T/p913" erdos-913/scripts/second.cpp && "$T/s913" 1e10 > "$T/a913" 2>/dev/null && "$T/p913" 10000000000 > "$T/b913" 2>/dev/null && [ "$(wc -l < "$T/a913")" = 7864 ] && cmp -s "$T/a913" "$T/b913" && cmp -s "$T/a913" <(gzip -dc erdos-913/A359747-terms-to-1e16.txt.gz | head -n 7864) && cmp -s <(grep -v "^#" erdos-913/oeis-b359747-first-1000.txt | awk 'NF==2' | head -n 1000) <(head -n 1000 "$T/a913") && [ "$(gzip -dc erdos-913/A359747-terms-to-1e16.txt.gz | wc -l)" = 2099547 ] && b913=$(python3 erdos-913/scripts/b913.py 2000000) && [ "$(echo "$b913" | tail -n 1)" = "385 1990656" ] && echo "Erdős 913 / A359747: two programs to 10^10 match the list and the b-file; 2,099,547 terms listed: ok" || { echo "Erdős 913 MISMATCH"; exit 1; }
python3 wins/render.py --check || exit 1
sn=$(python3 sorting-network-size/scripts/check.py); echo "$sn" | diff -q - sorting-network-size/scripts/check.out >/dev/null && echo "Sorting networks: exact s(n), n <= 6, and random checks: ok" || { echo "Sorting networks check FAILED"; exit 1; }
echo "== Huber Sidon witnesses =="
python3 huber-sidon/code/check.py 16 huber-sidon/witnesses/s16.txt | grep -q "^OK n=16 |M_n|=157 |A|=83 Sidon" && echo "s(16) >= 83 witness: ok" || { echo "s16 witness FAILED"; exit 1; }
python3 huber-sidon/code/check.py 17 huber-sidon/witnesses/s17.txt | grep -q "^OK n=17 |M_n|=193 |A|=96 Sidon" && echo "s(17) >= 96 witness: ok" || { echo "s17 witness FAILED"; exit 1; }
python3 huber-sidon/code/check.py 18 huber-sidon/witnesses/s18.txt | grep -q "^OK n=18 |M_n|=243 |A|=119 Sidon" && echo "s(18) >= 119 witness: ok" || { echo "s18 witness FAILED"; exit 1; }
(cd huber-sidon/code && python3 cnf.py 18 123 "$T/c18.cnf" >/dev/null) && cmp -s "$T/c18.cnf" huber-sidon/cnf/c18-k123.cnf && echo "c18-k123.cnf regenerates byte for byte: ok" || { echo "CNF MISMATCH (n=18)"; exit 1; }
(cd huber-sidon/code && python3 cnf.py 17 96 "$T/c17.cnf" >/dev/null) && cmp -s "$T/c17.cnf" huber-sidon/cnf/c17-k96.cnf && echo "c17-k96.cnf regenerates byte for byte: ok" || { echo "CNF MISMATCH"; exit 1; }
echo "All checks passed."
