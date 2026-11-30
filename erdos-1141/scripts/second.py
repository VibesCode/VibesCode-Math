# Separately written check: tests each n directly with sympy's primality test (no sieve).
import sys
from math import gcd, isqrt
from sympy import isprime
X = int(sys.argv[1])
good = [n for n in range(X + 1)
        if all(isprime(n - k * k) for k in range(isqrt(n) + 1) if k * k < n and gcd(n, k) == 1)]
print(" ".join(map(str, good)))
