module

public import OAI.NumberTheory.Transcendence.Eff.Vector

/-! # Semideciding span by any enumerable family -/

public section

namespace OAI.NumberTheory.Transcendence.Effective.Vector

/-- No equality test is needed on the index type `ι`. -/
lemma semi_span_range_mem :
    Can (VSR R M, enumerate R ⟶ₑ addOps M ⟶ₑ smulOps R M ⟶ₑ semiEqE M ⟶ₑ
      VIDX ι, enumerate ι ⟶ₑ
      INPUT (v : ι → M) (x : M), semi (x ∈ Submodule.span R (Set.range v))) := by
  eff_intro' R M ι v x
  rw [← Finsupp.range_linearCombination, LinearMap.mem_range]
  eff

lemma semi_span_range_top :
    Can (VSR R M, enumerate R ⟶ₑ addOps M ⟶ₑ smulOps R M ⟶ₑ semiEqE M ⟶ₑ
      getE (⊤ : Submodule R M) ⟶ₑ VIDX ι, enumerate ι ⟶ₑ
      INPUT v : ι → M, semi (Submodule.span R (Set.range v) = ⊤)) := by
  simp only [eq_top_iff]
  eff [semi_span_range_mem]

end OAI.NumberTheory.Transcendence.Effective.Vector
