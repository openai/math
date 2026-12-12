module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Calculus of matrix exponentials

Includes analyticity with the elementwise matrix norm, derivative at zero
and along lines, and characterization of a one-parameter subgroup by its
derivative at zero.
-/

public section

namespace OAI.NumberTheory.Transcendence.MExp

open Matrix NormedSpace

variable {ι 𝕜 K : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜] [RCLike K]
  [NormedAlgebra 𝕜 K]

theorem strict_zero (𝕜 : Type*) [RCLike 𝕜] [NormedAlgebra 𝕜 K] :
    HasStrictFDerivAt exp (ContinuousLinearMap.id 𝕜 (Matrix ι ι K)) 0 :=
  open scoped Matrix.Norms.Operator in hasStrictFDerivAt_exp_zero

theorem deriv_right (A : Matrix ι ι K) (t : 𝕜) :
    HasDerivAt (fun s : 𝕜 => exp (s • A)) (exp (t • A) * A) t :=
  open scoped Matrix.Norms.Operator in hasDerivAt_exp_smul_const A t

theorem deriv_left (A : Matrix ι ι K) (t : 𝕜) :
    HasDerivAt (fun s : 𝕜 => exp (s • A)) (A * exp (t • A)) t :=
  open scoped Matrix.Norms.Operator in hasDerivAt_exp_smul_const' A t

open scoped Matrix.Norms.Operator in
private theorem analytic_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (i : E →L[𝕜] Matrix ι ι K) (j : Matrix ι ι K →L[𝕜] E) (x : E) :
    AnalyticAt 𝕜 (fun y => j (exp (i y))) x :=
  (j.analyticAt _).comp ((exp_analytic _).comp (i.analyticAt x))

open scoped Matrix.Norms.Elementwise in
theorem analytic (𝕜 : Type*) [RCLike 𝕜] [NormedAlgebra 𝕜 K] (A : Matrix ι ι K) :
    AnalyticAt 𝕜 exp A :=
  analytic_aux (ContinuousLinearMap.id 𝕜 (Matrix ι ι K))
    (ContinuousLinearMap.id 𝕜 (Matrix ι ι K)) A

theorem deriv_zero (𝕜 : Type*) [RCLike 𝕜] [NormedAlgebra 𝕜 K] (A : Matrix ι ι K) :
    HasDerivAt (fun s : 𝕜 => exp (s • A)) A 0 := by
  simpa using deriv_right A (0 : 𝕜)

theorem mul_exp_neg (A : Matrix ι ι K) : exp A * exp (-A) = 1 := by
  rw [← Matrix.exp_add_of_commute A (-A) (Commute.refl A).neg_right]
  simp

open scoped Matrix.Norms.Operator in
theorem one_param {f : 𝕜 → Matrix ι ι K} {A : Matrix ι ι K}
    (hz : f 0 = 1) (ha : ∀ s t, f (s+t) = f s * f t)
    (hd : HasDerivAt f A 0) (t : 𝕜) :
    f t = exp (t • A) := by
  have h1 (u : 𝕜) : HasDerivAt f (f u * A) u := by
    have hu : HasDerivAt f A (u-u) := by simpa using hd
    have h : HasDerivAt (fun s => f (s-u)) A u := by
      simpa [Function.comp_def] using! hu.scomp (h := fun x => x-u) u ((hasDerivAt_id' u).sub_const u)
    simpa [← ha] using! h.const_mul (f u)
  have h2 (u : 𝕜) : HasDerivAt (fun s => f s * exp (s • -A)) 0 u := by
    simpa [mul_assoc] using! (h1 u).mul (deriv_left (-A) u)
  have h : f t * exp (-(t • A)) = 1 := by
    simpa [hz] using is_const_of_deriv_eq_zero (fun u => (h2 u).differentiableAt)
      (fun u => (h2 u).deriv) t 0
  have k : exp (-(t • A)) * exp (t • A) = 1 := by simpa using mul_exp_neg (-(t • A))
  exact left_inv_eq_right_inv h k

theorem map_exp_of_mul {κ : Type*} [Fintype κ] [DecidableEq κ]
    {F : Matrix ι ι K → Matrix κ κ K} {L : Matrix ι ι K →L[K] Matrix κ κ K}
    (h1 : F 1 = 1) (hm : ∀ A B, F (A * B) = F A * F B)
    (hd : HasFDerivAt F L 1) (A : Matrix ι ι K) :
    F (exp A) = exp (L A) := by
  open scoped Matrix.Norms.Elementwise in
  simpa using one_param (f := fun t : K => F (exp (t • A))) (A := L A) (by simpa)
    (fun s t => by
      rw [add_smul, Matrix.exp_add_of_commute, hm]
      exact ((Commute.refl A).smul_left s).smul_right t)
    (HasFDerivAt.comp_hasDerivAt _ (by simpa) (deriv_zero K A))
    (1 : K)

theorem hasSum (A : Matrix ι ι K) :
    HasSum (fun n => (n.factorial : K)⁻¹ • A ^ n) (exp A) := by
  open scoped Matrix.Norms.Operator in
  simpa only [expSeries_apply_eq] using! expSeries_hasSum_exp (𝕂 := K) A

theorem exp_of_square_zero {A : Matrix ι ι K} (h : A * A = 0) : exp A = 1 + A := by
  rw [← (hasSum A).tsum_eq, tsum_eq_sum (s := {0,1})]
  · simp
  intro n hn
  simp at hn
  obtain ⟨m,rfl⟩ : ∃ m, n = 2 + m := ⟨n-2, by omega⟩
  simp [pow_add, pow_two, h]

omit [DecidableEq ι] in
theorem hasDerivAt_mulVec {f : 𝕜 → Matrix ι ι K} {A : Matrix ι ι K} {t : 𝕜}
    (h : HasDerivAt f A t) (v : ι → K) :
    HasDerivAt (fun s => f s *ᵥ v) (A *ᵥ v) t := by
  let L : Matrix ι ι K →L[𝕜] (ι → K) := {
    toFun := fun M => M *ᵥ v
    map_add' := fun _ _ => add_mulVec _ _ _
    map_smul' := fun _ _ => smul_mulVec _ _ _
    cont := continuous_id.matrix_mulVec continuous_const
  }
  open scoped Matrix.Norms.Elementwise in
  exact L.hasFDerivAt.comp_hasDerivAt _ h

theorem exp_mulVec_sub_mem {V : Submodule K (ι → K)} {A : Matrix ι ι K}
    (h : ∀ x ∈ V, A *ᵥ x ∈ V) {x} (hx : A *ᵥ x ∈ V) :
    exp A *ᵥ x - x ∈ V := by
  have hp (k : ℕ) : A ^ (k+1) *ᵥ x ∈ V := by
    induction k with
    | zero => simpa
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec]
      exact h _ ih
  have hc : Continuous (fun M : Matrix ι ι K => M *ᵥ x - x) := by fun_prop
  apply V.closed_of_finiteDimensional.mem_of_tendsto
    ((hc.tendsto _).comp (hasSum A).tendsto_sum_nat)
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  cases n with
  | zero => simp at hn
  | succ n =>
    rw [Function.comp_apply, Finset.sum_range_succ', add_mulVec, pow_zero, Nat.factorial_zero, Nat.cast_one,
      inv_one, one_smul, one_mulVec, add_sub_cancel_right, sum_mulVec]
    exact V.sum_mem (fun k _ => by rw [smul_mulVec]; exact V.smul_mem _ (hp k))

theorem exp_mulVec_mem {V : Submodule K (ι → K)} {A : Matrix ι ι K}
    (h : ∀ x ∈ V, A *ᵥ x ∈ V) {x} (hx : x ∈ V) :
    exp A *ᵥ x ∈ V := by
  simpa using V.add_mem (exp_mulVec_sub_mem h (h _ hx)) hx

theorem exp_mulVec_eq {A : Matrix ι ι K} {x} (hx : A *ᵥ x = 0) :
    exp A *ᵥ x = x := by
  exact sub_eq_zero.mp (show _ ∈ (⊥ : Submodule K (ι → K)) from
    exp_mulVec_sub_mem (by simp) hx)

theorem of_exp_mulVec_sub_mem {V : Submodule K (ι → K)} {A : Matrix ι ι K} {x}
    (h : ∀ t : 𝕜, exp (t • A) *ᵥ x - x ∈ V) :
    A *ᵥ x ∈ V := by
  apply V.closed_of_finiteDimensional.mem_of_tendsto
    (hasDerivAt_mulVec (deriv_zero 𝕜 A) x).tendsto_slope
  filter_upwards with t
  rw [slope_def_module, zero_smul, exp_zero, one_mulVec]
  exact (V.restrictScalars 𝕜).smul_mem _ (h t)

theorem exp_mulVec_eq_iff (𝕜 : Type*) [RCLike 𝕜] [NormedAlgebra 𝕜 K]
    (A : Matrix ι ι K) (x : ι → K) :
    (∀ t : 𝕜, exp (t • A) *ᵥ x = x) ↔ A *ᵥ x = 0 :=
  ⟨fun h => of_exp_mulVec_sub_mem (V := ⊥) (𝕜 := 𝕜) (fun t => sub_eq_zero.mpr (h t)),
    fun h t => exp_mulVec_eq (by rw [smul_mulVec,h,smul_zero])⟩

end OAI.NumberTheory.Transcendence.MExp
