module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Ahead
public import OAI.NumberTheory.Langlands.LatticeModifications.Venue

/-!
# A fixed allowance for wall crossing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}

namespace FieldSetup.Scope.Quake
open scoped Classical
variable (q : l.Quake)

/-- A fixed choice of toll cost (arbitrary if none exists). -/
def toll : ℝ :=
  if q.shape.Ordinary then 0 else if h : ∃ c, q.Toll c then h.choose else 0

abbrev tariff := (p:ℝ) * q.toll

lemma toll_of_ordinary (h : q.shape.Ordinary) : q.toll = 0 := ite_eq_left h

lemma toll_nonneg : 0 ≤ q.toll := by
  unfold toll
  split
  · exact le_rfl
  · split
    · rename_i h
      exact h.choose_spec.1
    · exact le_rfl

lemma tariff_nonneg : 0 ≤ q.tariff := mul_nonneg (Nat.cast_nonneg _) q.toll_nonneg

lemma tariff_of_ordinary (h : q.shape.Ordinary) : q.tariff = 0 := by
  simp [tariff, q.toll_of_ordinary h]

lemma toll_spec (h : ∃ c, q.Toll c) : q.Toll q.toll := by
  by_cases ho : q.shape.Ordinary
  · exact ⟨q.toll_nonneg, .inl ho⟩
  · rw [toll, ite_eq_right ho, dite_eq_left h]
    exact h.choose_spec

end FieldSetup.Scope.Quake

variable {y : ℕ → S.QuakeShape}

abbrev Venue.tariff (v : Venue l y) (k : ℕ) := (v.quake k).tariff

end OAI.NumberTheory.Langlands.LatticeModifications

