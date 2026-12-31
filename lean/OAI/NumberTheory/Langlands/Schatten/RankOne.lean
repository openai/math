module

public import OAI.NumberTheory.Langlands.Schatten.HS
public import OAI.NumberTheory.Langlands.Schatten.TC
public import OAI.NumberTheory.Langlands.StrongerNorm.StrongerNormLift

/-! # Rank-one operators and Schatten norms -/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace OAI.NumberTheory.Langlands.Schatten

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

theorem sum_enorm_mul_le {ι A B : Type*} [NNNorm A] [NNNorm B] {s : Finset ι}
    {f : ι → A} {g : ι → B} {a b : ℝ≥0∞}
    (hf : ∑ i ∈ s, ‖f i‖ₑ ^ 2 ≤ a ^ 2) (hg : ∑ i ∈ s, ‖g i‖ₑ ^ 2 ≤ b ^ 2) :
    ∑ i ∈ s, ‖f i‖ₑ * ‖g i‖ₑ ≤ a * b := by
  rw [← ennreal_sq_le_sq, mul_pow]
  refine le_trans ?_ (mul_le_mul' hf hg)
  simp only [enorm_eq_nnnorm]
  exact_mod_cast Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖f i‖₊) (fun i => ‖g i‖₊)

theorem enorm_inner_le (x y : E) : ‖inner 𝕜 x y‖ₑ ≤ ‖x‖ₑ * ‖y‖ₑ := by
  have h := ENNReal.ofReal_le_ofReal (norm_inner_le_norm (𝕜 := 𝕜) x y)
  rwa [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm, ofReal_norm] at h

theorem enorm_inner_self (x : E) : ‖inner 𝕜 x x‖ₑ = ‖x‖ₑ ^ 2 := by
  rw [← ofReal_norm, inner_self_eq_norm_sq_to_K, enorm_sq]
  simp

open InnerProductSpace

variable (𝕜)

@[simp] theorem eTraceNorm_rankOne (y : F) (x : E) :
    eTraceNorm (rankOne 𝕜 y x) = ‖y‖ₑ * ‖x‖ₑ := by
  apply le_antisymm
  · refine eTraceNorm_le_iff.mpr fun n u hu v hv => le_trans ?_
      (sum_enorm_mul_le (hv.enorm Finset.univ y) (hu.enorm Finset.univ x))
    refine Finset.sum_le_sum fun i _ => ?_
    rw [rankOne_apply, inner_smul_right, enorm_mul, enorm_inner_symm, mul_comm]
  · simpa using enorm_le_eTraceNorm (rankOne 𝕜 y x)

@[simp] theorem eHsNorm_rankOne (y : F) (x : E) :
    eHsNorm (rankOne 𝕜 y x) = ‖y‖ₑ * ‖x‖ₑ := by
  apply le_antisymm
  · rw [← ennreal_sq_le_sq, mul_pow]
    refine eHsNorm_sq_le_iff.mpr fun n u hu => le_trans ?_
      (mul_le_mul_right (hu.enorm Finset.univ x) _)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [rankOne_apply, enorm_smul, mul_pow, enorm_inner_symm, mul_comm]
  · simpa using enorm_le_eHsNorm (rankOne 𝕜 y x)

@[simp] theorem isHS_rankOne (y : F) (x : E) : IsHS (rankOne 𝕜 y x) := by
  rw [IsHS, eHsNorm_rankOne]
  exact ENNReal.mul_lt_top enorm_lt_top enorm_lt_top

@[simp] theorem hsNorm_rankOne (y : F) (x : E) :
    hsNorm (rankOne 𝕜 y x) = ‖y‖ * ‖x‖ := by simp [hsNorm, ENNReal.toReal_mul]

/-- The rank-one map into `HS`. -/
def HS.rankOne : F →L[𝕜] E →L⋆[𝕜] HS 𝕜 E F :=
  (hsStronger 𝕜 E F).lift₂ (InnerProductSpace.rankOne 𝕜) fun y x =>
    (eHsNorm_rankOne 𝕜 y x).le

@[simp] theorem HS.val_rankOne (y : F) (x : E) :
    (HS.rankOne 𝕜 y x).val = InnerProductSpace.rankOne 𝕜 y x := rfl

@[simp] theorem HS.norm_rankOne (y : F) (x : E) :
    ‖HS.rankOne 𝕜 y x‖ = ‖y‖ * ‖x‖ := by rw [← HS.hsNorm_val, HS.val_rankOne, hsNorm_rankOne]

theorem HS.norm_rankOne_le : ‖HS.rankOne 𝕜 (E := E) (F := F)‖ ≤ 1 :=
  StrongerNorm.norm_lift₂_le _ _ _

@[simp] theorem isTraceClass_rankOne (y : F) (x : E) : IsTraceClass (rankOne 𝕜 y x) := by
  rw [IsTraceClass, eTraceNorm_rankOne]
  exact ENNReal.mul_lt_top enorm_lt_top enorm_lt_top

@[simp] theorem traceNorm_rankOne (y : F) (x : E) :
    traceNorm (rankOne 𝕜 y x) = ‖y‖ * ‖x‖ := by simp [traceNorm, ENNReal.toReal_mul]

/-- The rank-one map into `TC`. -/
def TC.rankOne : F →L[𝕜] E →L⋆[𝕜] TC 𝕜 E F :=
  (traceStronger 𝕜 E F).lift₂ (InnerProductSpace.rankOne 𝕜) fun y x =>
    (eTraceNorm_rankOne 𝕜 y x).le

@[simp] theorem TC.val_rankOne (y : F) (x : E) :
    (TC.rankOne 𝕜 y x).val = InnerProductSpace.rankOne 𝕜 y x := rfl

@[simp] theorem TC.norm_rankOne (y : F) (x : E) :
    ‖TC.rankOne 𝕜 y x‖ = ‖y‖ * ‖x‖ := by rw [← TC.traceNorm_val, TC.val_rankOne, traceNorm_rankOne]

theorem TC.norm_rankOne_le : ‖TC.rankOne 𝕜 (E := E) (F := F)‖ ≤ 1 :=
  StrongerNorm.norm_lift₂_le _ _ _

end OAI.NumberTheory.Langlands.Schatten
