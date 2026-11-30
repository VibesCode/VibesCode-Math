import sys
from math import isqrt
X=int(sys.argv[1]); out=sys.argv[2]
E=[3,6,11,15,22,27,35,38,42,55,59,66,78,83,87,95,110,118,123,131,143,150,187,210,222,227,255,262,266,278,299,303,323,326,395,402,447,483,502,551,563,590,618,635,678,735,755,838,843,867,902,930,942,1003,1007,1034,1091,1162,1190,1295,1326,1482,1523,1770,1790,2067,2103,2407,2483,2598,2782,3422,3495,4686,5447,5727,6563]
ES=set(E)
def R(c):
    Q=0
    for t in range(c): Q|=1<<(t*t)
    S2=0
    for t in range(c): S2|=Q<<(t*t)
    Rm=0
    for t in range(c): Rm|=S2>>(t*t)
    return Rm,S2,Q
blocks=[];lo=0
while lo<=X:
    c=isqrt(lo)+1; Rm,_,_=R(c); hi=lo
    assert (Rm>>lo)&1 or lo in ES
    while hi+1<=X and ((Rm>>(hi+1))&1 or hi+1 in ES): hi+=1
    blocks.append((lo,hi-lo+1,c)); lo=hi+1
for e in E:
    c=isqrt(e)+1; _,S2,Q=R(c); assert ((S2>>e)&Q)==0 and e<c*c
head=open('lean/Head.lean').read().replace('end S1148\n','')
L=[head]
L.append("def E : List ℕ := %s\n"%E)
L.append("def B : List (ℕ × ℕ × ℕ) := [%s]\n"%", ".join("(%d, %d, %d)"%b for b in blocks))
for i,(lo,w,c) in enumerate(blocks):
    L.append("theorem b%d : blk (maskOf E) %d %d %d = true := by decide +kernel\n"%(i,lo,w,c))
L.append("""def chain : List (ℕ × ℕ × ℕ) → ℕ → ℕ → Bool
  | [], s, X => decide (X < s)
  | (lo, w, _) :: l, s, X => decide (lo = s) && chain l (lo + w) X

lemma chain_spec : ∀ (l : List (ℕ × ℕ × ℕ)) (s X : ℕ), chain l s X = true →
    (∀ b ∈ l, blk (maskOf E) b.1 b.2.1 b.2.2 = true) →
    ∀ n, s ≤ n → n ≤ X → n ∈ E ∨ Erdos1148.Erdos1148Prop n := by
  intro l
  induction l with
  | nil => intro s X h _ n h1 h2; simp [chain] at h; omega
  | cons b l ih =>
    obtain ⟨lo, w, c⟩ := b
    intro s X h hb n h1 h2
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    by_cases hn : n < lo + w
    · exact blk_spec (hb _ (List.mem_cons_self ..)) n h1 hn
    · exact ih _ X h (fun b hb' => hb b (List.mem_cons_of_mem _ hb')) n (by omega) h2

theorem chain_ok : chain B 0 %d = true := by decide +kernel

theorem all_blk : ∀ b ∈ B, blk (maskOf E) b.1 b.2.1 b.2.2 = true := by
  simp only [B, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, imp_true_iff, and_true]
  exact ⟨%s⟩
""" % (X, ", ".join("b%d"%i for i in range(len(blocks)))))
for e in E:
    c=isqrt(e)+1
    L.append("theorem n%d : ¬ Erdos1148.Erdos1148Prop %d := nrep_spec (e := %d) (c := %d) (by decide +kernel)\n"%(e,e,e,c))
L.append("""theorem exc_spec : ∀ e ∈ E, ¬ Erdos1148.Erdos1148Prop e := by
  simp only [E, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, imp_true_iff, and_true]
  exact ⟨%s⟩

theorem main_iff : ∀ n ≤ %d, (¬ Erdos1148.Erdos1148Prop n ↔ n ∈ E) := by
  intro n hn
  constructor
  · intro h
    rcases chain_spec B 0 %d chain_ok all_blk n (Nat.zero_le _) hn with h' | h'
    · exact h'
    · exact absurd h' h
  · exact exc_spec n

end S1148
""" % (", ".join("n%d"%e for e in E), X, X))
open(out,'w').write("\n".join(L))
print(len(blocks))
