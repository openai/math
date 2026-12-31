module

public import Mathlib.Basic.Real.Basic

/-!
# Cube API
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction

variable {ι : Type*}

def InCube (x : ι → ℝ) : Prop := ∀ i, |x i| ≤ 1

def corner (ξ : ι → Bool) (i : ι) : ℝ := if ξ i then 1 else -1

lemma abs_corner (ξ : ι → Bool) (i : ι) : |corner ξ i| = 1 := by
  unfold corner; split <;> simp

lemma corner_inCube (ξ : ι → Bool) : InCube (corner ξ) :=
  fun i => (abs_corner ξ i).le

end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction
