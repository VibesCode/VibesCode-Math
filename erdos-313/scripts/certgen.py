from sympy import factorint, primitive_root, isprime
import json
roots=[2217342227,1729101023519,5998279018951962403,43296350362823,54276895434139407247582854229]
SMALL=10**6
certs={}
def build(p):
    if p<SMALL or p in certs: return
    f=factorint(p-1); a=primitive_root(p)
    certs[p]=(a,sorted(f))
    for q in f: build(q)
for r in roots: assert isprime(r); build(r)
order=sorted(certs)
small=sorted(set(q for p in certs for q in certs[p][1] if q<SMALL) | {11,17,23,31,47059,101,157,1979,10093,16879,7,61,167,733,17137,183571})
print(len(certs),"lucas certs; small primes",len(small),max(small))
for p in order: print(p,certs[p])
json.dump({"certs":{str(p):certs[p] for p in order},"small":small},open('certs.json','w'))
