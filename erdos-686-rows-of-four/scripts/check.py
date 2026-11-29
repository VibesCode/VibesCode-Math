"""Engine checks for Erdős 686, rows of four (k = 4). Exact integer arithmetic only."""
import math, sys
from math import prod

def P(t, k=4): return prod(t + i for i in range(1, k + 1))

# 1. The fold identity (m+1)(m+2)(m+3)(m+4) = (m^2+5m+5)^2 - 1.
assert all(P(t) == (t*t + 5*t + 5)**2 - 1 for t in range(10000))
print("fold identity: ok for t < 10000")

# 2. Direct search: for N = s^2, 2 <= s <= 9, every n <= NMAX, find m with P(m) = N*P(n).
NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 200000
def find_m(target):
    # P is increasing in m; P(m) ~ (m+2.5)^4. Start near the 4th root and step.
    m = max(0, math.isqrt(math.isqrt(target)) - 3)
    while P(m) < target: m += 1
    return m if P(m) == target else None
hits = []
for s in range(2, 10):
    N = s * s
    for n in range(NMAX + 1):
        m = find_m(N * P(n))
        if m is not None and m >= n + 4: hits.append((N, n, m))
print(f"direct search k=4, N in 4..81 squares, n <= {NMAX}: {len(hits)} solutions", hits)

# 3. Control: the same direct search finds solutions for non-square targets (so it can say yes).
ctrl = [(N, n, find_m(N * P(n))) for N in (14, 15, 22) for n in range(3000) if find_m(N * P(n)) is not None and find_m(N*P(n)) >= n + 4]
print("control, non-square targets 14, 15, 22, n < 3000:", ctrl[:6], "count", len(ctrl))
assert ctrl, "control failed"
