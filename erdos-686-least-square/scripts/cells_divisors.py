# square targets N=s^2; k=2: s^2 (n+1)(n+2) = (m+1)(m+2), m>=n+2.  x=2m+3,y=2n+3: x^2 - s^2 y^2 = 1 - s^2
# k=4: U=m^2+5m+5, V=n^2+5n+5: U^2 - s^2 V^2 = 1 - s^2. m>=n+4.
# both: (sY-X)(sY+X)=s^2-1, d=sY-X in [1,s)
import math
def sols(s,k):
    out=[]
    M=s*s-1
    for d in range(1,s):
        if M%d: continue
        e=M//d
        if (d+e)%(2*s) or (e-d)%2: continue
        Y=(d+e)//(2*s); X=(e-d)//2
        if k==2:
            if Y%2==1 and X%2==1 and Y>=3 and X>=3:
                n=(Y-3)//2; m=(X-3)//2
                if m>=n+2: out.append((n,m))
        else:
            # Y = n^2+5n+5
            disc=4*Y+5
            if Y<5 or X<5: continue
            r=math.isqrt(disc); r2=math.isqrt(4*X+5)
            if r*r==disc and r>=5 and (r-5)%2==0 and r2>=0 and r2*r2==4*X+5 and (r2-5)%2==0:
                n=(r-5)//2; m=(r2-5)//2
                if m>=n+4: out.append((n,m))
    return out
for k in (2,4):
    hits=[(s,sols(s,k)) for s in range(2,5001) if sols(s,k)]
    print(k,len(hits),hits[:25])
