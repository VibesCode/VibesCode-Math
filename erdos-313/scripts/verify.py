# Second program: for each of the 11 numbers, factor with sympy, check squarefree, every factor prime
# (sympy isprime, BPSW, plus a Miller-Rabin pass with 40 fixed bases), and sum 1/p + 1/n == 1 exactly.
from sympy import factorint, isprime
from fractions import Fraction as F
nums=[2,6,42,1806,47058,2214502422,52495396602,5998279018951962402,8490421583559688410706771261086,
      35979351189199316534587473905773572006,2318487344461212044808266715505249967391337588451045543300838]
def mr(n):
    if n<2: return False
    d=n-1;s=0
    while d%2==0: d//=2;s+=1
    for a in [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173]:
        if a%n==0: continue
        x=pow(a,d,n)
        if x in (1,n-1): continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1: break
        else: return False
    return True
for n in nums:
    f=factorint(n); P=sorted(f)
    ok=all(e==1 for e in f.values()) and all(isprime(p) and mr(p) for p in P) and sum(F(1,p) for p in P)+F(1,n)==1
    print(n, P, ok)
