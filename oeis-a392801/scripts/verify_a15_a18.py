# Exact check of a(15)..a(18) with the Moebius closed forms (no sieving of the range), as in verify.py:
#   Q(X) = #squarefree <= X,  S(X) = sum of squarefree <= X.
# For each term: Q(x) = k, Q(x-1) = k-1 (so x is squarefree and is the k-th one) and S(x) = r^2.
# Usage: python3 verify_a15_a18.py   (plain Python 3, under a minute)
import math
T = [(844873944185, 513621768234, 465803418379), (997408607146, 606351724374, 549900186093),
     (2315900921539, 1407898935283, 1276823096873), (4714383385183, 2866001428232, 2599175784252)]
N = math.isqrt(max(t[0] for t in T)) + 1
mu = bytearray(N + 1); sgn = [1] * (N + 1); isp = bytearray([1]) * (N + 1)
for p in range(2, N + 1):
    if isp[p]:
        isp[2 * p::p] = bytearray(len(range(2 * p, N + 1, p)))
        for j in range(p, N + 1, p): sgn[j] = -sgn[j]
        for j in range(p * p, N + 1, p * p): mu[j] = 1          # mu[j] = 1 marks "not squarefree"
def QS(X):
    q = s = 0
    for d in range(1, math.isqrt(X) + 1):
        if not mu[d]:
            m = X // (d * d); q += sgn[d] * m; s += sgn[d] * d * d * m * (m + 1) // 2
    return q, s
for x, k, r in T:
    q, s = QS(x); q1, s1 = QS(x - 1)
    assert q == k and q1 == k - 1 and s - s1 == x and s == r * r, (x, k)
    print(f"x = {x}: Q = {k}, S = {s} = {r}^2")
print("ALL OK")
