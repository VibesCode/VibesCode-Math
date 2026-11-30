# Cheap check of the k <= 16 Lean proof without the 10 GB kernel build.
# Reads every piece claim "(prod t in Ico x y) % p = r" from VibesCodeMathLarge/Erdos1056UpTo16/P*.lean and checks that
#  (1) the pieces tile [b0, b16) with no gap or overlap, and every boundary b_i is a piece endpoint;
#  (2) each claimed residue r equals the residue computed by res.c (passed in on stdin, lines "j x y r");
#  (3) within each interval [b_i, b_{i+1}) the product of the piece residues is 1 mod p.
# The kernel proves each piece claim; this script checks that the claims fit together as Solution.lean says.
import sys, re, glob
p = 169916011
b = [1309628, 18412282, 44736403, 44831452, 46789288, 57243055, 59449243, 86843188, 108076991, 108853378,
     111309734, 121283196, 129898422, 144445797, 145598173, 151727984, 157387060]
claims = []
for f in sorted(glob.glob(sys.argv[1] + '/P*.lean')):
    for x, y, q, r in re.findall(r'Finset\.Ico (\d+) (\d+), t\) % (\d+) = (\d+)', open(f).read()):
        assert int(q) == p; claims.append((int(x), int(y), int(r)))
claims.sort()
assert claims[0][0] == b[0] and claims[-1][1] == b[-1]
assert all(claims[i][1] == claims[i + 1][0] for i in range(len(claims) - 1)), 'gap or overlap'
ends = {c[0] for c in claims} | {claims[-1][1]}
assert all(x in ends for x in b), 'boundary not a piece endpoint'
c_res = {(int(x), int(y)): int(r) for _, x, y, r in (l.split() for l in sys.stdin if l.strip())}
assert len(c_res) == len(claims) and all(c_res[(x, y)] == r for x, y, r in claims), 'residue mismatch'
for i in range(16):
    prod = 1
    for x, y, r in claims:
        if b[i] <= x < b[i + 1]: prod = prod * r % p
    assert prod == 1, i
print(f"{len(claims)} pieces tile [{b[0]}, {b[-1]}); residues match res.c; all 16 interval products are 1 mod p: OK")
