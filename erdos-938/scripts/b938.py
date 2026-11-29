# Second program for Erdos 938: powerful test by factoring with a smallest-prime-factor sieve, scan 1..N.
import sys
N=int(sys.argv[1]); spf=bytearray(0)
import array
s=array.array('I',[0])*(N+1)
for i in range(2,N+1):
    if s[i]==0:
        for j in range(i,N+1,i):
            if s[j]==0: s[j]=i
def powerful(m):
    while m>1:
        p=s[m]; e=0
        while m%p==0: m//=p; e+=1
        if e==1: return False
    return True
P=[m for m in range(1,N+1) if powerful(m)]
c=0
for i in range(len(P)-2):
    if P[i+1]-P[i]==P[i+2]-P[i+1]: c+=1; print("AP",P[i],P[i+1],P[i+2])
print("N",N,"powerful",len(P),"progressions",c)
