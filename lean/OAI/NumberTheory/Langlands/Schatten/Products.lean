module

public import OAI.NumberTheory.Langlands.Schatten.HSBasis
public import OAI.NumberTheory.Langlands.Schatten.TCIdeal
public import OAI.NumberTheory.Langlands.Schatten.RankOne

/-! # Products of Hilbert–Schmidt operators and inclusion of trace class -/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace OAI.NumberTheory.Langlands.Schatten

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]

variable [CompleteSpace F] [CompleteSpace G]
  {S : F →L[𝕜] G} {T : E →L[𝕜] F}

open ContinuousLinearMap

/-- A product of Hilbert–Schmidt operators is trace class. -/
theorem eTraceNorm_comp_le_eHsNorm (S : F →L[𝕜] G) (T : E →L[𝕜] F) :
    eTraceNorm (S ∘L T) ≤ eHsNorm S * eHsNorm T := by
  rw [← eHsNorm_adjoint S]
  refine eTraceNorm_le_iff.mpr fun n x hx y hy => le_trans ?_
    (sum_enorm_mul_le (hy.sum_le_eHsNorm Finset.univ S.adjoint)
      (hx.sum_le_eHsNorm Finset.univ T))
  refine Finset.sum_le_sum fun i _ => ?_
  rw [comp_apply, ← adjoint_inner_left]
  exact enorm_inner_le _ _

theorem IsHS.isTraceClass_comp (hS : IsHS S) (hT : IsHS T) : IsTraceClass (S ∘L T) :=
  (eTraceNorm_comp_le_eHsNorm S T).trans_lt (ENNReal.mul_lt_top hS hT)

theorem IsHS.traceNorm_comp_le (hS : IsHS S) (hT : IsHS T) :
    traceNorm (S ∘L T) ≤ hsNorm S * hsNorm T := by
  rw [hsNorm, hsNorm, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_lt_top hS hT).ne (eTraceNorm_comp_le_eHsNorm S T)

namespace HS

variable (𝕜 E F G) in
/-- The product into trace class. -/
def compTC : HS 𝕜 F G →L[𝕜] HS 𝕜 E F →L[𝕜] TC 𝕜 E G :=
  (traceStronger 𝕜 E G).lift₂ ((compL 𝕜 E F G).bilinearComp (valL 𝕜 F G) (valL 𝕜 E F))
    fun S T => (eTraceNorm_comp_le_eHsNorm S.val T.val).trans_eq (by rw [eHsNorm_val, eHsNorm_val])

variable (𝕜 E F G) in
theorem norm_compTC_le : ‖compTC 𝕜 E F G‖ ≤ 1 := StrongerNorm.norm_lift₂_le _ _ _

@[simp] theorem val_compTC (S : HS 𝕜 F G) (T : HS 𝕜 E F) :
    (compTC 𝕜 E F G S T).val = S.val ∘L T.val := rfl

end HS

variable [CompleteSpace E]

theorem eTraceNorm_adjoint_comp_self (T : E →L[𝕜] F) :
    eTraceNorm (T.adjoint ∘L T) = eHsNorm T ^ 2 := by
  refine le_antisymm ?_ ?_
  · simpa [sq] using eTraceNorm_comp_le_eHsNorm T.adjoint T
  · refine eHsNorm_sq_le_iff.mpr fun n x hx =>
      le_trans ?_ (hx.sum_le_eTraceNorm hx Finset.univ _)
    simp only [comp_apply, adjoint_inner_right, enorm_inner_self, le_refl]

theorem isTraceClass_adjoint_comp_self :
    IsTraceClass (T.adjoint ∘L T) ↔ IsHS T := by
  simp [IsTraceClass, IsHS, eTraceNorm_adjoint_comp_self, ENNReal.pow_lt_top_iff]

theorem eHsNorm_sq_le (T : E →L[𝕜] F) :
    eHsNorm T ^ 2 ≤ eTraceNorm T * ‖T‖ₑ := by
  simpa [eTraceNorm_adjoint_comp_self] using eTraceNorm_comp_le T.adjoint T

theorem eHsNorm_le (T : E →L[𝕜] F) : eHsNorm T ≤ eTraceNorm T := by
  rw [← ennreal_sq_le_sq]
  refine (eHsNorm_sq_le T).trans ?_
  rw [sq]
  exact mul_le_mul_right (enorm_le_eTraceNorm T) _

theorem IsTraceClass.isHS (h : IsTraceClass T) : IsHS T := (eHsNorm_le T).trans_lt h

theorem IsTraceClass.hsNorm_le (h : IsTraceClass T) : hsNorm T ≤ traceNorm T :=
  ENNReal.toReal_mono h.eTraceNorm_lt_top.ne (eHsNorm_le T)

namespace TC

variable (𝕜 E F) in
/-- Inclusion of trace class in Hilbert–Schmidt class. -/
def toHS : TC 𝕜 E F →L[𝕜] HS 𝕜 E F :=
  LinearMap.mkContinuous
    { toFun := fun T => ⟨T.val, T.isTraceClass.isHS⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun T => by
      rw [one_mul, ← HS.hsNorm_val, ← TC.traceNorm_val]
      exact T.isTraceClass.hsNorm_le

@[simp] theorem val_toHS (T : TC 𝕜 E F) : (toHS 𝕜 E F T).val = T.val := rfl

end TC
end OAI.NumberTheory.Langlands.Schatten
