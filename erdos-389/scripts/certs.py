import sys, json
N=int(sys.argv[1])
A=[0,1,5,4,207,206,2475,984,8171,8170,45144,45143]
LIM=2*max(A[:N+1])+N+5
s=bytearray([1])*(LIM+1); s[0]=s[1]=0
for i in range(2,int(LIM**.5)+1):
    if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
primes=[i for i in range(LIM+1) if s[i]]
def leg(p,m):
    t=0
    while m: m//=p; t+=m
    return t
def vL(p,n,k): return leg(p,n+k-1)-leg(p,n-1)
def vU(p,n,k): return leg(p,n+2*k-1)-leg(p,n+k-1)
out={}
for n in range(1,N+1):
    a=A[n]; cert=[]
    for k in range(1,a):
        for p in primes:
            if p>n+2*k: raise Exception((n,k))
            if vU(p,n,k)<vL(p,n,k): cert.append(p); break
    # a works
    assert all(vU(p,n,a)>=vL(p,n,a) for p in primes if p<=n+2*a)
    out[n]=cert
    print(n,a,len(cert),max(cert) if cert else 0,len(set(cert)))
json.dump(out,open('certs.json','w'))
allp=sorted(set(p for c in out.values() for p in c)); print("distinct primes",len(allp),"max",allp[-1])
