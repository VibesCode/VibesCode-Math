# Checks the three solver logs for A400464 (Erdős 425) against the claimed values, using only the standard library.
# For every witness set in the logs: inside {1..n}, no repeats, the claimed size, and all products of two
# distinct elements distinct. CP-SAT lines must be OPTIMAL with bound equal to value. The SAT/CaDiCaL lines must
# report a valid witness of the claimed size and no set one larger. All three programs must give the table below.
import ast, sys
from itertools import combinations
D = sys.argv[1] if len(sys.argv) > 1 else "erdos-425/logs"
CLAIM = {60: 30, 61: 31, 62: 31, 63: 31, 64: 31,   # published in OEIS A400464
         65: 32, 66: 32, 67: 33, 68: 33, 69: 33, 70: 33, 71: 34, 72: 35, 73: 36, 74: 36}
def good(n, S, k):
    if len(S) != k or len(set(S)) != k or min(S) < 1 or max(S) > n: return False
    seen = set()
    for a, b in combinations(S, 2):
        if a * b in seen: return False
        seen.add(a * b)
    return True
bad = 0; got = {"cpsat": {}, "maxsat": {}, "sat": {}}; sets = 0
for line in open(f"{D}/cpsat-65-74.log"):
    f = line.split(None, 5); n, st, v, bd = int(f[0]), f[1], int(f[2]), int(f[3])
    S = ast.literal_eval(f[5]); sets += 1
    if st != "OPTIMAL" or v != bd or not good(n, S, v): bad += 1; print("cpsat bad", n)
    got["cpsat"][n] = v
for line in open(f"{D}/maxsat-60-74.log"):
    f = line.split(None, 3); n, v = int(f[0]), int(f[1]); S = ast.literal_eval(f[3]); sets += 1
    if not good(n, S, v): bad += 1; print("maxsat bad", n)
    got["maxsat"][n] = v
for line in open(f"{D}/sat-60-74.txt"):
    f = line.split(); n, k = int(f[0]), int(f[2])
    if f[4:6] != ["True", "valid"] or f[6] != "True" or f[8] != str(k) or f[10] != "False": bad += 1; print("sat bad", n)
    got["sat"][n] = k
for name, g in got.items():
    for n, v in g.items():
        if CLAIM.get(n) != v: bad += 1; print(name, "disagrees at", n)
for n in range(65, 75):
    if not all(n in g for g in got.values()): bad += 1; print("missing", n)
for p in (67, 71, 73):
    if CLAIM[p] != CLAIM[p - 1] + 1: bad += 1; print("a(p) = a(p-1)+1 fails at", p)
print(f"witness sets checked {sets}, values 65..74 from three programs, failures {bad}")
print("OK" if bad == 0 else "FAILED")
