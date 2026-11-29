from math import isqrt
def isq(X):
    if X<2: return X
    x=1<<((X.bit_length()+1)//2)  # >= sqrt
    for _ in range(64):
        y=(x+X//x)//2
        if y>=x: break
        x=y
    return x
bad=[];sq=[]
for s in range(2,2379):
    for n in range(48):
        V=n*n+5*n+5
        if V>=s: continue
        X=s*s*(V*V-1)+1
        r=isq(X); assert r==isqrt(X)
        if r*r==X:
            Y=4*r+5; r2=isq(Y)
            sq.append((s,n,r))
            if r2*r2==Y: bad.append((s,n,r,(r2-5)//2))
print(len(sq),sq[:10]); print(bad)
