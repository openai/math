module

public import OAI.NumberTheory.Langlands.OC.Scale
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod

/-!
# Based spaces at the ordinary coordinate scale

For Paper 1 Def. `amb:ordinary`. We keep the named finite basis sets, so our
coordinate maps can simply be matrices; see `Mat`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.OC

open Filter

/-- A varying finite basis with cardinal bound at a specified dimension grade. -/
structure Space (s : Scale) where
  grade : ℕ
  basis : s.ι → Type
  [fintype (i) : Fintype (basis i)]
  bound : ∃ C : ℕ, ∀ᶠ i in s.U, Fintype.card (basis i) ≤ C * s.K i ^ grade

attribute [instance] Space.fintype

namespace Space

variable {s : Scale}

abbrev unit (s : Scale) : Space s where
  grade := 0
  basis _ := Unit
  bound := ⟨1, .of_forall <| by simp⟩

abbrev tensor (X Y : Space s) : Space s where
  grade := X.grade + Y.grade
  basis i := X.basis i × Y.basis i
  bound := by
    obtain ⟨C, hC⟩ := X.bound
    obtain ⟨D, hD⟩ := Y.bound
    refine ⟨C * D, ?_⟩
    filter_upwards [hC, hD] with i hx hy
    rw [Fintype.card_prod, pow_add, mul_mul_mul_comm]
    exact Nat.mul_le_mul hx hy

/-- We usually only need this when grades agree. -/
abbrev bip (X Y : Space s) : Space s where
  grade := max X.grade Y.grade
  basis i := X.basis i ⊕ Y.basis i
  bound := by
    obtain ⟨C, hC⟩ := X.bound
    obtain ⟨D, hD⟩ := Y.bound
    refine ⟨C + D, ?_⟩
    filter_upwards [hC, hD] with i hx hy
    rw [Fintype.card_sum, add_mul]
    refine Nat.add_le_add (hx.trans ?_) (hy.trans ?_)
    · exact Nat.mul_le_mul_left _ <| Nat.pow_le_pow_right (s.K_pos _) (le_max_left ..)
    · exact Nat.mul_le_mul_left _ <| Nat.pow_le_pow_right (s.K_pos _) (le_max_right ..)

/-- Rank after taking normalized growth along the coordinate ultrafilter. -/
def rank (X : Space s) : ℝ :=
  s.lim fun i ↦ Fintype.card (X.basis i) / (s.K i : ℝ) ^ X.grade

end Space

end OAI.NumberTheory.Langlands.OC
