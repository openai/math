module

public import OAI.NumberTheory.Langlands.HilbRep.Map
public import OAI.NumberTheory.Langlands.HilbRep.SemiBasic

/-!
# Smooth seminorm of intertwiners
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.HilbRep

variable {G : Type*} [Group G] [TopologicalSpace G] [IsMatrixLie G]
variable {π σ : HilbRep G} (L : π →L[ℂ] σ) (h : π.Intertwines σ L)

lemma semi_smoothMap_le (d : ℕ) (x : π.Smooth) :
    σ.semi d (smoothMap L h x) ≤ ‖L‖ * π.semi d x := by
  rw [semi_le_iff]
  intro xs hd hx
  rw [← smoothMap_dρs, val_smoothMap]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((π.semi_le_iff d x _).mp le_rfl xs hd hx) (norm_nonneg _))

end OAI.NumberTheory.Langlands.HilbRep
