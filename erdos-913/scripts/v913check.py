# Independent recheck for s913 output: full factorisation (Miller-Rabin + Pollard rho) of n and n+1 for a sample of
# listed terms (every one of the last 500 and a random 3000), and of random non-listed neighbours of powerful numbers.
import sys, random, math
def ip(n):
    if n<2: return False
    for p in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n%p==0: return n==p
    d=n-1;s=0
    while d%2==0: d//=2;s+=1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        x=pow(a,d,n)
        if x in (1,n-1): continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1: break
        else: return False
    return True
def rho(n):
    if n%2==0: return 2
    while True:
        c=random.randrange(1,n); f=lambda x:(x*x+c)%n; x=y=random.randrange(2,n); d=1
        while d==1: x=f(x); y=f(f(y)); d=math.gcd(abs(x-y),n)
        if d!=n: return d
def fac(n,out):
    if n==1: return
    if ip(n): out[n]=out.get(n,0)+1; return
    for p in range(2,1000):
        if n%p==0:
            while n%p==0: out[p]=out.get(p,0)+1; n//=p
            return fac(n,out)
    d=rho(n); fac(d,out); fac(n//d,out)
def good(n):
    f={}; fac(n,f); fac(n+1,f); e=list(f.values()); return len(set(e))==len(e)
terms=[int(l.split()[1]) for l in open(sys.argv[1])]
S=set(terms); random.seed(1)
samp=terms[-500:]+random.sample(terms,min(3000,len(terms)))
bad=[n for n in samp if not good(n)]
print("listed terms rechecked",len(samp),"bad",len(bad),bad[:5])
X=terms[-1]; miss=0; tested=0
while tested<3000:
    b=random.randint(1,100); a=random.randint(1,int(math.isqrt(X//b**3)) if X//b**3>0 else 1); P=a*a*b**3
    for n in (P-1,P):
        if 1<=n<=X and n not in S:
            tested+=1
            if good(n): miss+=1; print("MISSED",n)
print("non-listed neighbours tested",tested,"wrongly rejected",miss)
