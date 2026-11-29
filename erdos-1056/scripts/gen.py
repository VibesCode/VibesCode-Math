import sys
p=int(sys.argv[1]); bs=list(map(int,sys.argv[2].split(','))); k=len(bs)-1; name=sys.argv[3]
CH=100000
def pm(a,L):
    r=1
    for x in range(a,a+L): r=r*x%p
    return r
out=[]
out.append(f"""namespace W{name}

def pm (p a : ℕ) : ℕ → ℕ
  | 0 => 1 % p
  | L + 1 => pm p a L * (a + L) % p

lemma prod_mod (p a L c : ℕ) (h : a + L = c) : (∏ x ∈ Finset.Ico a c, x) % p = pm p a L := by
  subst h
  induction L with
  | zero => simp [pm]
  | succ L ih =>
    rw [← add_assoc, Finset.prod_Ico_succ_top (by omega), pm, Nat.mul_mod, ih, Nat.mul_mod_mod]

lemma split (p a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    (∏ x ∈ Finset.Ico a c, x) % p = ((∏ x ∈ Finset.Ico a b, x) % p * ((∏ x ∈ Finset.Ico b c, x) % p)) % p := by
  rw [← Finset.prod_Ico_consecutive _ hab hbc, Nat.mul_mod]
""")
ivs=[]
pc=0
for j in range(k):
    a,c=bs[j],bs[j+1]
    pts=list(range(a,c,CH))+[c]
    pieces=[]
    for t in range(len(pts)-1):
        x,y=pts[t],pts[t+1]; r=pm(x,y-x)
        out.append(f"theorem piece{pc} : (∏ x ∈ Finset.Ico {x} {y}, x) % {p} = {r} := by\n  rw [prod_mod {p} {x} {y-x} {y} rfl]; decide +kernel\n")
        pieces.append((x,y,pc)); pc+=1
    # chain
    steps=[]
    for t in range(len(pieces)-1):
        x=pieces[t][0]; y=pieces[t][1]
        steps.append(f"split {p} {x} {y} {c} (by norm_num) (by norm_num), piece{pieces[t][2]}")
    steps.append(f"piece{pieces[-1][2]}")
    out.append(f"theorem iv{j} : (∏ x ∈ Finset.Ico {a} {c}, x) ≡ 1 [MOD {p}] := by\n  unfold Nat.ModEq\n  rw [{', '.join(steps)}]\n")
out.append(f"end W{name}\n")
print("\n".join(out))
