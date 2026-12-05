module

public import OAI.Yamabe.Boundary.TorusFrequencies
public import OAI.Yamabe.Sobolev.ModeDerivatives

namespace OAI

/-!
Fourier multipliers for the collar Poisson operator.
-/

public section
noncomputable section
namespace Yamabe.Boundary

open Sobolev TorusCap

lemma mu_pow_bound (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, mu k ^ s ≤ C * frequencyWeight s k := by
  rcases le_total 0 s with hs|hs
  · obtain ⟨c, hc, h⟩ := mu_bound
    refine ⟨c ^ s, by positivity, fun k => ?_⟩
    rw [frequencyWeight, ← Real.mul_rpow hc.le (by positivity)]
    exact Real.rpow_le_rpow (mu_pos k).le (h k) hs
  · obtain ⟨c, hc, h⟩ := bound_mu
    refine ⟨(c⁻¹) ^ s, by positivity, fun k => ?_⟩
    rw [frequencyWeight, ← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      ((inv_mul_le_iff₀ hc).mpr (h k)) hs

lemma bound_mu_pow (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, frequencyWeight s k ≤ C * mu k ^ s := by
  obtain ⟨c, hc, h⟩ := mu_pow_bound (-s)
  refine ⟨c, hc, fun k => ?_⟩
  specialize h k
  rw [frequencyWeight_neg, ← div_eq_mul_inv, le_div_iff₀ (frequencyWeight_pos ..),
      Real.rpow_neg (mu_pos k).le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos (mu_pos k) _)] at h
  rwa [mul_comm]

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private def scaleL (s t : ℝ) : Modes (Fin 3) E s →L[ℝ] Modes (Fin 3) E t :=
  Modes.byScalar (fun k => mu k ^ (s - t)) (by
    obtain ⟨c, _, h⟩ := mu_pow_bound (s - t)
    refine ⟨c, fun k => ?_⟩
    rw [abs_of_pos (Real.rpow_pos_of_pos (mu_pos k) _), mul_comm]
    apply le_trans (mul_le_mul_of_nonneg_right (h k) (frequencyWeight_pos ..).le)
    rw [mul_assoc, ← frequencyWeight_add, sub_add_cancel])

private lemma scaleL_left (s t : ℝ) (x : Modes (Fin 3) E s) :
    scaleL t s (scaleL s t x) = x := by
  apply Modes.ext
  funext k
  rw [scaleL, scaleL, Modes.coef_byScalar, Modes.coef_byScalar]
  dsimp only
  rw [smul_smul, ← Real.rpow_add (mu_pos k), sub_add_sub_cancel,
      sub_self, Real.rpow_zero, one_smul]

def muScale (s t : ℝ) : Modes (Fin 3) E s ≃L[ℝ] Modes (Fin 3) E t where
  __ := (scaleL s t).toLinearMap
  invFun := scaleL t s
  left_inv := scaleL_left s t
  right_inv := scaleL_left t s
  continuous_toFun := (scaleL s t).continuous
  continuous_invFun := (scaleL t s).continuous

@[simp] lemma coef_muScale (s t : ℝ) (x : Modes (Fin 3) E s) :
    (muScale s t x).coef = fun k => (mu k ^ (s - t)) • x.coef k := by
  change (scaleL s t x).coef = _
  rw [scaleL, Modes.coef_byScalar]

@[simp] lemma muScale_symm (s t : ℝ) : (muScale (E := E) s t).symm = muScale t s := by
  rfl

local notation:arg "Trace " m:arg E:arg =>
  Modes (Fin 3) E (((m : ℕ) : ℝ) - 1/2)

/-- The positive scalar rate, as an operator dropping regularity by one. -/
def muDrop (m : ℕ) : Trace (m+1) E ≃L[ℝ] Trace m E :=
  muScale _ _

lemma coef_muDrop (m : ℕ) (x : Trace (m+1) E) :
    (muDrop m x).coef = fun k => mu k • x.coef k := by
  have h : ((m+1 : ℕ) : ℝ) - 1/2 - (m - 1/2) = 1 := by push_cast; ring
  rw [muDrop, coef_muScale, h]
  simp

/-- A tangential derivative in the hexagonal frame, divided by the rate. -/
def vhat (i : Fin 3) (m : ℕ) : Trace m E →L[ℝ] Trace m E :=
  (Modes.byScalar (fun k => -(freq k (Hexagonal.e i) / mu k)) (by
    refine ⟨1, fun k => ?_⟩
    rw [abs_neg, abs_div, abs_of_pos (mu_pos k), one_mul]
    exact mul_le_of_le_one_right (frequencyWeight_pos ..).le
      ((div_le_one (mu_pos k)).mpr (abs_freq_e_le ..)))).comp
    Modes.reflFreq.toContinuousLinearEquiv.toContinuousLinearMap

lemma coef_vhat (i m) (x : Trace m E) (k) :
    (vhat i m x).coef k = -(freq k (Hexagonal.e i) / mu k) • x.coef (-k) := by
  simp [vhat]

/-- The tangential operator `∑ b i ∂_{Hexagonal.e i}`, divided by the rate. -/
def bhat (b : Fin 3 → E →L[ℝ] F) (m : ℕ) : Trace m E →L[ℝ] Trace m F :=
  ∑ i, (Modes.map (b i)).comp (vhat i m)

lemma bhat_def (b : Fin 3 → E →L[ℝ] F) (m : ℕ) :
    bhat b m = ∑ i, (Modes.map (b i)).comp (vhat i m) := by rfl

lemma coef_bhat (b : Fin 3 → E →L[ℝ] F) (m) (x : Trace m E) (k) :
    (bhat b m x).coef k =
      ∑ i, -(freq k (Hexagonal.e i) / mu k) • b i (x.coef (-k)) := by
  simp [bhat, sum_apply, Modes.coef_sum, coef_vhat]

end Yamabe.Boundary

end

end

end OAI
