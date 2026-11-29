# Second program: checks the witness directly (each interval product mod p, multiplied in Python big-int
# blocks of 10^4 then reduced), primality by sympy, and strict increase.
import sys, sympy
p=2374649
b=[653599,689780,789934,845578,869140,946502,950027,1410795,1428148,1505510,1529072,1584716,1684870,2374649]
assert sympy.isprime(p)
assert all(b[i]<b[i+1] for i in range(13))
for i in range(13):
    r=1; x=b[i]
    while x<b[i+1]:
        y=min(x+10000,b[i+1]); blk=1
        for t in range(x,y): blk*=t
        r=r*(blk%p)%p; x=y
    print(i, b[i], b[i+1], r); assert r==1, i
print("WITNESS OK: p prime, 13 intervals, every product = 1 mod p")
