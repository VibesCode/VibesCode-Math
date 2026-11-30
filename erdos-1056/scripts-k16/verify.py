# Second program: checks the witness directly (each interval product mod p, multiplied in Python big-int
# blocks of 10^4 then reduced), primality by sympy, and strict increase.
import sys, sympy
p=169916011
b=[1309628,18412282,44736403,44831452,46789288,57243055,59449243,86843188,108076991,108853378,111309734,121283196,129898422,144445797,145598173,151727984,157387060]
assert sympy.isprime(p)
assert all(b[i]<b[i+1] for i in range(16))
for i in range(16):
    r=1; x=b[i]
    while x<b[i+1]:
        y=min(x+10000,b[i+1]); blk=1
        for t in range(x,y): blk*=t
        r=r*(blk%p)%p; x=y
    print(i, b[i], b[i+1], r); assert r==1, i
print("WITNESS OK: p prime, 16 intervals, every product = 1 mod p")
