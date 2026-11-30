import sys
from math import isqrt
X=int(sys.argv[1])
E=set([3,6,11,15,22,27,35,38,42,55,59,66,78,83,87,95,110,118,123,131,143,150,187,210,222,227,255,262,266,278,299,303,323,326,395,402,447,483,502,551,563,590,618,635,678,735,755,838,843,867,902,930,942,1003,1007,1034,1091,1162,1190,1295,1326,1482,1523,1770,1790,2067,2103,2407,2483,2598,2782,3422,3495,4686,5447,5727,6563])
def R(s,lim):
    sq=[t*t for t in range(s+1)]
    S2=0; Q=sum(1<<q for q in sq)
    for q in sq: S2|=Q<<q
    Rm=0
    for q in sq: Rm|=S2>>q
    return Rm
blocks=[]; lo=0
while lo<=X:
    s=isqrt(lo); Rm=R(s,0)
    hi=lo
    while hi+1<=X and (((Rm>>(hi+1))&1) or (hi+1 in E)): hi+=1
    # n=lo itself must be covered or exception
    assert ((Rm>>lo)&1) or lo in E, lo
    blocks.append((lo,hi,s)); lo=hi+1
print(len(blocks)); print(blocks[:12]); print(blocks[-3:])
