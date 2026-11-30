# Second program: exact big-integer check, no primes or valuations. For each n <= 11 and each k <= a(n):
# L_k = n (n+1) ... (n+k-1), U_k = (n+k) ... (n+2k-1), updated incrementally; reports the least k with U_k % L_k == 0.
import sys
try:
    from gmpy2 import mpz  # GMP integers; same arithmetic, faster
except ImportError:
    mpz = int
A=[0,1,5,4,207,206,2475,984,8171,8170,45144,45143]
N=int(sys.argv[1])
for n in range(1,N+1):
    L=mpz(1); U=mpz(1); least=None
    for k in range(1, A[n]+1):
        L*=n+k-1
        U=U*(n+2*k-2)*(n+2*k-1)//(n+k-1) if k>1 else n+1
        if U % L == 0: least=k; break
    print(n, least, least==A[n], flush=True)
