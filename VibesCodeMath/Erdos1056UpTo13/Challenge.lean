module

public import FormalConjectures.ErdosProblems.«1056»

@[expose] public section

/-! Challenge: the statement only. The proof is in `Solution.lean`. -/

/-!
Erdős Problem 1056 for every k from 2 to 13.

formal-conjectures `Erdos1056.erdos_1056` asks: for every k ≥ 2, is there a prime p and boundaries
b₀ < b₁ < … < b_k such that the product of the integers in each [b_i, b_{i+1}) is ≡ 1 (mod p)?
This is that statement with k restricted to 2 ≤ k ≤ 13, using the upstream definition
`Erdos1056.AllModProdEqualsOne` unchanged.
-/

theorem erdos_1056_up_to_thirteen :
    ∀ k : ℕ, 2 ≤ k → k ≤ 13 → ∃ (p : ℕ) (_ : p.Prime) (b : Fin (k + 1) → ℕ) (_ : StrictMono b),
      Erdos1056.AllModProdEqualsOne p b := by
  sorry
