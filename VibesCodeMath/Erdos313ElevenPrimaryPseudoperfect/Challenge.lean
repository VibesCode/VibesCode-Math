module

public import FormalConjectures.ErdosProblems.«313»

@[expose] public section

/-! Challenge: the statement only. The proof is in `Solution.lean`. -/

/-!
Erdős Problem 313: at least eleven primary pseudoperfect numbers.

formal-conjectures `Erdos313.erdos_313.variants.exists_at_least_eight_primary_pseudoperfect` states
`8 ≤ Set.encard {n | IsPrimaryPseudoperfect n}`. This statement raises 8 to 11, using the upstream
definitions unchanged (a primary pseudoperfect number m ≥ 2 has a nonempty set P of primes with
∑ 1/p = 1 − 1/m).
-/

theorem erdos_313_at_least_eleven_primary_pseudoperfect :
    11 ≤ Set.encard {n | Erdos313.IsPrimaryPseudoperfect n} := by
  sorry
