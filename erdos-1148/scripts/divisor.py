# Second program: divisor method (as in the OEIS PARI program). n is representable iff for some x <= m=isqrt(n),
# r = n - x^2 = y^2 - z^2 = (y-z)(y+z) with y <= m: pick d | r, d <= r/d, same parity, y = (d + r/d)/2 <= m.
# r = 0 gives y = z. Lists the n <= X with no representation.
import sys
from math import isqrt
X = int(sys.argv[1])
def rep(n):
    m = isqrt(n)
    for x in range(m, -1, -1):
        r = n - x*x
        if r == 0: return True
        d = 1
        while d*d <= r:
            if r % d == 0:
                e = r // d
                if (d + e) % 2 == 0 and (d + e)//2 <= m: return True
            d += 1
    return False
bad = [n for n in range(X+1) if not rep(n)]
print(len(bad)); print(bad)
