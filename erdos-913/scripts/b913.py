# brute force for A359747 up to N: factor n(n+1) with a sieve, test distinct exponents
import sys
N=int(sys.argv[1]); M=N+2
spf=list(range(M+1))
for i in range(2,int(M**.5)+1):
    if spf[i]==i:
        for j in range(i*i,M+1,i):
            if spf[j]==j: spf[j]=i
def exps(m):
    out=[]
    while m>1:
        p=spf[m];e=0
        while m%p==0: m//=p;e+=1
        out.append(e)
    return out
c=0
for n in range(1,N+1):
    e=exps(n)+exps(n+1)
    if len(set(e))==len(e): c+=1; print(c,n)
