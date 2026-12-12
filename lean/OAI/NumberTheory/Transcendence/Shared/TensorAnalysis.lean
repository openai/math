module

public import OAI.NumberTheory.Transcendence.Shared.TensorWedge
public import OAI.NumberTheory.Transcendence.Shared.Matrix.Exp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-!
# Analysis of concrete tensor powers

Continuity, norm bounds, derivative at the identity, and compatibility
with exponential. Matrix norms here are entrywise sup norms.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Matrix NormedSpace
open scoped Matrix.Norms.Elementwise

variable {ι κ d β K : Type*}

theorem norm_mulVec_le_card [SeminormedRing K] [Fintype ι] [Fintype κ]
    (A : Matrix ι κ K) (x : κ → K) :
    ‖A *ᵥ x‖ ≤ (Fintype.card κ : ℝ) * ‖A‖ * ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [mul_assoc]
  calc
    _ ≤ ∑ _j : κ, ‖A‖ * ‖x‖ :=
      norm_sum_le_of_le _ (fun j _ => (norm_mul_le ..).trans (mul_le_mul
        A.norm_entry_le_entrywise_sup_norm (norm_le_pi_norm x j)
        (norm_nonneg _) (norm_nonneg _)))
    _ = _ := by simp

namespace TPower

open MatrixApprox

section
variable [NormedField K] [Fintype d] [DecidableEq d]

theorem norm_piKVec_le {μ : d → Type*} [∀ k, Fintype (μ k)] (v : ∀ k, μ k → K) :
    ‖piKVec v‖ ≤ ∏ k, ‖v k‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [piKVec_apply, norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => norm_le_pi_norm _ _)

variable [Fintype ι]

theorem norm_tmat_le [Fintype κ] (A : Matrix ι κ K) :
    ‖tmat d A‖ ≤ ‖A‖ ^ Fintype.card d := by
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro i j
  rw [tmat_apply, norm_prod, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun _ _ => A.norm_entry_le_entrywise_sup_norm)

theorem norm_wedge_le (v : d → ι → K) :
    ‖wedge v‖ ≤ ((Fintype.card d).factorial : ℝ) * ∏ k, ‖v k‖ := by
  rw [wedge_eq_sum, ← Fintype.card_perm, ← Finset.card_univ,
    ← nsmul_eq_mul, ← Finset.sum_const]
  apply norm_sum_le_of_le
  intro σ _
  have e : ‖((σ.sign : ℤ) : K)‖ = 1 := by
    rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
  rw [norm_smul, e, one_mul, ← Equiv.prod_comp σ (fun k => ‖v k‖)]
  exact norm_piKVec_le _

variable [Fintype β] [DecidableEq β]

theorem norm_flatten (x : (β → d → ι) → K) : ‖flatten x‖ = ‖x‖ :=
  le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      (fun i => norm_le_pi_norm x (Function.curry i)))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      (fun i => norm_le_pi_norm (flatten x) (Function.uncurry i)))

theorem norm_twedge_le (v : β → (d → ι) → K) :
    ‖twedge v‖ ≤ ((Fintype.card β).factorial : ℝ) * ∏ k, ‖v k‖ := by
  rw [twedge, norm_flatten]
  exact norm_wedge_le _

end

section
variable [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [Fintype d]

@[fun_prop]
theorem continuous_piKVec {μ : d → Type*} :
    Continuous (piKVec (μ := μ) (R := K)) := by
  unfold piKVec; fun_prop

@[fun_prop]
theorem continuous_tmat : Continuous (tmat d (R := K) (ι := ι) (κ := κ)) := by
  apply continuous_matrix
  intro i j
  simp only [tmat_apply]
  fun_prop

variable [DecidableEq d]

@[fun_prop]
theorem continuous_tLie [DecidableEq ι] :
    Continuous (fun A : Matrix ι ι K => tLie d A) := by
  apply continuous_matrix
  intro i j
  simp only [tLie_apply, Matrix.sum_apply, slot_apply']
  fun_prop

@[fun_prop]
theorem continuous_wedge : Continuous (wedge (R := K) (β := d) (ι := ι)) := by
  unfold wedge; fun_prop

omit [Fintype d] [DecidableEq d] in
@[fun_prop]
theorem continuous_twedge [Fintype β] [DecidableEq β] :
    Continuous (twedge (R := K) (β := β) (d := d) (ι := ι)) := by
  apply continuous_pi
  intro i
  simp only [twedge_apply]
  fun_prop

end

@[fun_prop]
theorem continuous_detector [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    [Fintype β] [DecidableEq β] {X : Type*} [TopologicalSpace X]
    {v : X → β → (d → ι) → K} {w : X → (d → ι) → K}
    (hv : Continuous v) (hw : Continuous w) :
    Continuous (fun x => detector (v x) (w x)) := by
  simp only [detector_apply]
  refine continuous_twedge.comp' (continuous_pi ?_)
  rintro (_|k)
  · exact hw
  · exact (continuous_apply k).comp hv

section
variable [Fintype d] [DecidableEq d] [Fintype ι] [DecidableEq ι] [RCLike K]

theorem hasFDerivAt_tmat_one :
    HasFDerivAt (tmat d) ((tLie d).toContinuousLinearMap) (1 : Matrix ι ι K) := by
  let m : ContinuousMultilinearMap K (fun _ : d => Matrix ι ι K)
      (Matrix (d → ι) (d → ι) K) := {
    toMultilinearMap := piKroneckerMulti
    cont := by
      apply continuous_matrix
      intro i j
      change Continuous (fun A : d → Matrix ι ι K => ∏ k, A k (i k) (j k))
      fun_prop
  }
  let L : Matrix ι ι K →L[K] (d → Matrix ι ι K) :=
    ContinuousLinearMap.pi fun _ => .id _ _
  have e : (m.linearDeriv (L 1)).comp L = (tLie d).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro A
    change m.linearDeriv _ (L A) = tLie d A
    rw [ContinuousMultilinearMap.linearDeriv_apply, tLie_apply]
    rfl
  rw [← e]
  exact (m.hasFDerivAt (L 1)).comp 1 L.hasFDerivAt

theorem tmat_exp (A : Matrix ι ι K) :
    tmat d (exp A) = exp (tLie d A) :=
  MExp.map_exp_of_mul tmat_one tmat_mul hasFDerivAt_tmat_one A

theorem tmat_exp_mulVec_eq_iff (𝕜 : Type*) [RCLike 𝕜] [NormedAlgebra 𝕜 K]
    (A : Matrix ι ι K) (x : (d → ι) → K) :
    (∀ t : 𝕜, tmat d (exp (t • A)) *ᵥ x = x) ↔ tLie d A *ᵥ x = 0 := by
  have h (t : 𝕜) : tLie d (t • A) = t • tLie d A := map_smul ((tLie d).restrictScalars 𝕜) t A
  simp only [tmat_exp, h]
  exact MExp.exp_mulVec_eq_iff 𝕜 _ _

theorem hasDerivAt_tmat_of_one {𝕜 : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 K]
    {f : 𝕜 → Matrix ι ι K} {t : 𝕜} {A : Matrix ι ι K}
    (h : HasDerivAt f A t) (h1 : f t = 1) :
    HasDerivAt (fun s => tmat d (f s)) (tLie d A) t :=
  ((hasFDerivAt_tmat_one (d := d) (ι := ι) (K := K)).restrictScalars 𝕜).comp_hasDerivAt_of_eq
    t h h1.symm

end

end TPower

end OAI.NumberTheory.Transcendence
