module

public import OAI.NumberTheory.Langlands.Schatten.HS
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Orthonormal-basis formulas for the Hilbert–Schmidt norm -/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace OAI.NumberTheory.Langlands.Schatten

open Langlands

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

variable {ι : Type*} {T : E →L[𝕜] F}
open ContinuousLinearMap

section lp
variable {A : ι → Type*} [∀ i, NormedAddCommGroup (A i)]

theorem memℓp_two_iff {x : ∀ i, A i} :
    Memℓp x 2 ↔ Summable (fun i => ‖x i‖ ^ 2) := by
  rw [memℓp_gen_iff (by norm_num)]
  simp

theorem lp_norm_sq (x : lp A 2) :
    ‖x‖ ^ 2 = ∑' i, ‖x i‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (by norm_num) x

theorem lp_enorm_sq (x : lp A 2) :
    ‖x‖ₑ ^ 2 = ∑' i, ‖x i‖ₑ ^ 2 := by
  simp_rw [enorm_sq, lp_norm_sq]
  exact ENNReal.ofReal_tsum_of_nonneg (by intro; positivity)
    (memℓp_two_iff.mp (lp.memℓp x))

end lp

theorem parseval (b : HilbertBasis ι 𝕜 E) (x : E) :
    ∑' i, ‖inner 𝕜 (b i) x‖ₑ ^ 2 = ‖x‖ₑ ^ 2 := by
  simpa only [HilbertBasis.repr_apply_apply, LinearIsometryEquiv.enorm_map]
    using (lp_enorm_sq (b.repr x)).symm

variable [CompleteSpace E] [CompleteSpace F]

theorem eHsNorm_sq_adjoint_le (b : HilbertBasis ι 𝕜 E) (T : E →L[𝕜] F) :
    eHsNorm T.adjoint ^ 2 ≤ ∑' i, ‖T (b i)‖ₑ ^ 2 := by
  refine eHsNorm_sq_le_iff.mpr fun n x hx => ?_
  calc
    _ = ∑' j, ∑' i, ‖inner 𝕜 (x j) (T (b i))‖ₑ ^ 2 := by
      rw [tsum_fintype]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← parseval b]
      refine tsum_congr fun i => ?_
      rw [adjoint_inner_right, enorm_inner_symm]
    _ ≤ _ := by
      rw [ENNReal.tsum_comm]
      refine ENNReal.tsum_le_tsum fun i => ?_
      rw [tsum_fintype]
      exact hx.enorm _ _

theorem eHsNorm_adjoint_le (T : E →L[𝕜] F) : eHsNorm T.adjoint ≤ eHsNorm T :=
  ennreal_sq_le_sq.mp ((eHsNorm_sq_adjoint_le (basis 𝕜 E) T).trans
    ((basis 𝕜 E).orthonormal.bessel.tsum_le_eHsNorm T))

@[simp] theorem eHsNorm_adjoint (T : E →L[𝕜] F) : eHsNorm T.adjoint = eHsNorm T := by
  refine le_antisymm (eHsNorm_adjoint_le T) ?_
  simpa using eHsNorm_adjoint_le T.adjoint

@[simp] theorem hsNorm_adjoint (T : E →L[𝕜] F) : hsNorm T.adjoint = hsNorm T := by
  simp [hsNorm]

@[simp] theorem isHS_adjoint : IsHS T.adjoint ↔ IsHS T := by simp [IsHS]

theorem IsHS.adjoint (h : IsHS T) : IsHS T.adjoint := isHS_adjoint.mpr h

/-- Hilbert–Schmidt norm in any orthonormal basis. -/
theorem eHsNorm_sq (T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E) :
    eHsNorm T ^ 2 = ∑' i, ‖T (b i)‖ₑ ^ 2 := by
  refine le_antisymm ?_ (b.orthonormal.bessel.tsum_le_eHsNorm T)
  simpa using eHsNorm_sq_adjoint_le b T

theorem hsNorm_sq (T : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E) :
    hsNorm T ^ 2 = ∑' i, ‖T (b i)‖ ^ 2 := by
  rw [hsNorm, ← ENNReal.toReal_pow, eHsNorm_sq T b,
    ENNReal.tsum_toReal_eq (fun _ => (ENNReal.pow_lt_top enorm_lt_top).ne)]
  simp [ENNReal.toReal_pow]

theorem isHS_iff (b : HilbertBasis ι 𝕜 E) :
    IsHS T ↔ Summable (fun i => ‖T (b i)‖ ^ 2) := by
  constructor
  · intro h
    have h' : eHsNorm T ^ 2 < ⊤ := ENNReal.pow_lt_top h
    rw [eHsNorm_sq T b] at h'
    simpa [ENNReal.toReal_pow] using ENNReal.summable_toReal h'.ne
  · intro h
    have h' : eHsNorm T ^ 2 < ⊤ := by
      simp_rw [eHsNorm_sq T b, enorm_sq]
      exact h.tsum_ofReal_lt_top
    exact (ENNReal.pow_lt_top_iff.mp h').resolve_right (by decide)

theorem IsHS.hasSum (h : IsHS T) (b : HilbertBasis ι 𝕜 E) :
    HasSum (fun i => ‖T (b i)‖ ^ 2) (hsNorm T ^ 2) := by
  rw [hsNorm_sq T b]
  exact ((isHS_iff b).mp h).hasSum

end OAI.NumberTheory.Langlands.Schatten
