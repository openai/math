module

public import OAI.NumberTheory.Langlands.Schatten.TC
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import OAI.NumberTheory.Langlands.StrongerNorm.StrongerNormLift

/-! # The trace-class ideal -/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace OAI.NumberTheory.Langlands.Schatten

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]

variable (𝕜) in
theorem factor_unit {A : Type*} [NormedAddCommGroup A] [NormedSpace 𝕜 A] (x : A) :
    ∃ a : 𝕜, ‖a‖ₑ = ‖x‖ₑ ∧ ∃ y : A, ‖y‖ ≤ 1 ∧ a • y = x := by
  by_cases h : x = 0
  · exact ⟨0, by simp [h], 0, by simp, by simp [h]⟩
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr h
  have ha : (‖x‖ : 𝕜) ≠ 0 := by exact_mod_cast hnorm
  refine ⟨‖x‖, ?_, (‖x‖ : 𝕜)⁻¹ • x, ?_, smul_inv_smul₀ ha _⟩
  · rw [← ofReal_norm]
    simp
  · simp [norm_smul, hnorm]

variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]
  {S : F →L[𝕜] G} {T : E →L[𝕜] F}

open ContinuousLinearMap

theorem Bessel.map {ι : Type*} {x : ι → E} (hx : Bessel 𝕜 x) (hT : ‖T‖ ≤ 1) :
    Bessel 𝕜 (fun i => T (x i)) := by
  intro s y
  simp_rw [← adjoint_inner_right]
  refine (hx _ _).trans (pow_le_pow_left₀ (norm_nonneg _) ?_ _)
  simpa using T.adjoint.le_of_opNorm_le (by simpa using hT : ‖T.adjoint‖ ≤ 1) y

theorem eTraceNorm_adjoint_le (T : E →L[𝕜] F) :
    eTraceNorm T.adjoint ≤ eTraceNorm T := by
  refine eTraceNorm_le_iff.mpr fun n x hx y hy =>
    le_trans ?_ (hy.sum_le_eTraceNorm hx Finset.univ T)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [adjoint_inner_right, enorm_inner_symm]

@[simp] theorem eTraceNorm_adjoint (T : E →L[𝕜] F) : eTraceNorm T.adjoint = eTraceNorm T := by
  refine le_antisymm (eTraceNorm_adjoint_le T) ?_
  simpa using eTraceNorm_adjoint_le T.adjoint

@[simp] theorem traceNorm_adjoint (T : E →L[𝕜] F) : traceNorm T.adjoint = traceNorm T := by
  simp [traceNorm]

@[simp] theorem isTraceClass_adjoint : IsTraceClass T.adjoint ↔ IsTraceClass T := by
  simp [IsTraceClass]

theorem IsTraceClass.adjoint (h : IsTraceClass T) : IsTraceClass T.adjoint :=
  isTraceClass_adjoint.mpr h

omit [CompleteSpace G] in
theorem eTraceNorm_comp_le (S : F →L[𝕜] G) (T : E →L[𝕜] F) :
    eTraceNorm (S ∘L T) ≤ eTraceNorm S * ‖T‖ₑ := by
  obtain ⟨a, ha, U, hU, h⟩ := factor_unit 𝕜 T
  rw [← ha, ← h, comp_smul, eTraceNorm_smul, mul_comm]
  refine mul_le_mul_left (eTraceNorm_le_iff.mpr fun n x hx y hy => ?_) _
  exact (hx.map hU).sum_le_eTraceNorm hy Finset.univ S

theorem eTraceNorm_comp_left_le (S : F →L[𝕜] G) (T : E →L[𝕜] F) :
    eTraceNorm (S ∘L T) ≤ ‖S‖ₑ * eTraceNorm T := by
  rw [← eTraceNorm_adjoint, adjoint_comp, mul_comm]
  simpa using eTraceNorm_comp_le T.adjoint S.adjoint

theorem IsTraceClass.comp_left (h : IsTraceClass T) (S : F →L[𝕜] G) : IsTraceClass (S ∘L T) :=
  (eTraceNorm_comp_left_le _ _).trans_lt (ENNReal.mul_lt_top enorm_lt_top h)

omit [CompleteSpace G] in
theorem IsTraceClass.comp (h : IsTraceClass S) (T : E →L[𝕜] F) : IsTraceClass (S ∘L T) :=
  (eTraceNorm_comp_le _ _).trans_lt (ENNReal.mul_lt_top h enorm_lt_top)

theorem IsTraceClass.traceNorm_comp_left_le (h : IsTraceClass T) (S : F →L[𝕜] G) :
    traceNorm (S ∘L T) ≤ ‖S‖ * traceNorm T := by
  have hh := ENNReal.toReal_mono (ENNReal.mul_lt_top enorm_lt_top h.eTraceNorm_lt_top).ne
    (eTraceNorm_comp_left_le S T)
  simpa [traceNorm, ENNReal.toReal_mul] using hh

omit [CompleteSpace G] in
theorem IsTraceClass.traceNorm_comp_le (h : IsTraceClass S) (T : E →L[𝕜] F) :
    traceNorm (S ∘L T) ≤ traceNorm S * ‖T‖ := by
  have hh := ENNReal.toReal_mono (ENNReal.mul_lt_top h.eTraceNorm_lt_top enorm_lt_top).ne
    (eTraceNorm_comp_le S T)
  simpa [traceNorm, ENNReal.toReal_mul] using hh

namespace TC

/-- Adjoint on the ideal. -/
def adjoint : TC 𝕜 E F ≃ₗᵢ⋆[𝕜] TC 𝕜 F E where
  toFun T := ⟨T.val.adjoint, T.isTraceClass.adjoint⟩
  invFun T := ⟨T.val.adjoint, T.isTraceClass.adjoint⟩
  left_inv T := StrongerNorm.Space.ext T.val.adjoint_adjoint
  right_inv T := StrongerNorm.Space.ext T.val.adjoint_adjoint
  map_add' S T := StrongerNorm.Space.ext (map_add ContinuousLinearMap.adjoint S.val T.val)
  map_smul' c T := StrongerNorm.Space.ext (map_smulₛₗ ContinuousLinearMap.adjoint c T.val)
  norm_map' T := traceNorm_adjoint T.val

@[simp] theorem val_adjoint (T : TC 𝕜 E F) : (adjoint T).val = T.val.adjoint := rfl

@[simp] theorem adjoint_adjoint (T : TC 𝕜 E F) : adjoint (adjoint T) = T :=
  adjoint.symm_apply_apply T

variable (𝕜 E F G)

/-- Composition with a bounded operator on the left. -/
def postcomp : (F →L[𝕜] G) →L[𝕜] TC 𝕜 E F →L[𝕜] TC 𝕜 E G :=
  (traceStronger 𝕜 E G).lift₂ ((compL 𝕜 E F G).bilinearComp (.id _ _) (valL 𝕜 E F))
    fun S T => (eTraceNorm_comp_left_le S T.val).trans_eq (by rw [eTraceNorm_val])

/-- Composition with a bounded operator on the right. -/
def precomp : (E →L[𝕜] F) →L[𝕜] TC 𝕜 F G →L[𝕜] TC 𝕜 E G :=
  (traceStronger 𝕜 E G).lift₂ ((compL 𝕜 E F G).comp (valL 𝕜 F G)).flip
    fun T S => (eTraceNorm_comp_le S.val T).trans_eq (by rw [eTraceNorm_val, mul_comm])

theorem norm_postcomp_le : ‖postcomp 𝕜 E F G‖ ≤ 1 :=
  StrongerNorm.norm_lift₂_le _ _ _

omit [CompleteSpace G] in
theorem norm_precomp_le : ‖precomp 𝕜 E F G‖ ≤ 1 :=
  StrongerNorm.norm_lift₂_le _ _ _

variable {𝕜 E F G}

@[simp] theorem val_postcomp (S : F →L[𝕜] G) (T : TC 𝕜 E F) :
    (postcomp 𝕜 E F G S T).val = S ∘L T.val := rfl

omit [CompleteSpace G] in
@[simp] theorem val_precomp (S : TC 𝕜 F G) (T : E →L[𝕜] F) :
    (precomp 𝕜 E F G T S).val = S.val ∘L T := rfl

end TC
end OAI.NumberTheory.Langlands.Schatten
