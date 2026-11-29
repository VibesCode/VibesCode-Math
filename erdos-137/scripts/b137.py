# Independent brute check for s137.c: windows of k consecutive integers n..n+k-1 (n<=N) in which every member is
# {2,3}-powerful (for k=2,3, n.b. s137 only sees windows containing a powerful number coprime to 6, which holds for k>=4
# always but not for k=2,3), and exact products of k=4,5 consecutive integers that are powerful.
import sys
N=int(sys.argv[1])
spf=list(range(N+8))
for i in range(2,int((N+8)**.5)+1):
    if spf[i]==i:
        for j in range(i*i,N+8,i):
            if spf[j]==j: spf[j]=i
def fac(m):
    f={}
    while m>1:
        p=spf[m]; f[p]=f.get(p,0)+1; m//=p
    return f
F=[None,{}]+[fac(m) for m in range(2,N+8)]
pw23=[False]+[all(e>=2 for p,e in F[m].items() if p>3) for m in range(1,N+8)]
cop=[m%2 and m%3 for m in range(N+8)]
for k in (2,3,4,5):
    w=0; sol=0
    for n in range(1,N+1):
        if all(pw23[n+t] for t in range(k)):
            if k<4 and not any(cop[n+t] and n+t>1 for t in range(k)) and not any(n+t==1 for t in range(k)): continue
            w+=1
            tot={}
            for t in range(k):
                for p,e in F[n+t].items(): tot[p]=tot.get(p,0)+e
            if all(e>=2 for e in tot.values()): sol+=1; print("SOL",k,n)
    print("k",k,"windows",w,"powerful products",sol)
