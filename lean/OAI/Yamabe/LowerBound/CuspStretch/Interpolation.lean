module

public import OAI.Yamabe.MetricCollapse.CometricFamily
import OAI.Yamabe.MetricCollapse.CometricAlgebra
import Mathlib.Tactic.Module

/-!
Interpolation between the initial and stretched cometrics and its behavior under pullback.
-/

namespace OAI

noncomputable section
open scoped Yamabe.NormedInstances

namespace Yamabe.LowerBound.CuspStretch

open MetricCollapse

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def initialWeight (d : ℝ) (N : ℕ) : ℝ := ((1 + N * d) ^ 2)⁻¹

def interpolationWeight (b d : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  (Real.exp (2 * N * t * b) - 1 - t * (Real.exp (2 * N * b) - 1)) /
    (Real.exp (2 * N * b) - initialWeight d N)

lemma interpolationWeight_mul {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (N : ℕ) (t : ℝ) :
    interpolationWeight b d N t * (Real.exp (2 * N * b) - initialWeight d N) =
      Real.exp (2 * N * t * b) - 1 - t * (Real.exp (2 * N * b) - 1) := by
  rcases (show 0 ≤ 2 * N * b by positivity).eq_or_lt with hz | hp
  · unfold interpolationWeight
    rw [mul_right_comm _ t b, ← hz]
    simp
  have hk : initialWeight d N ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right
    (by positivity)))
  exact div_mul_cancel₀ _ (sub_ne_zero.mpr
    (hk.trans_lt (Real.one_lt_exp_iff.mpr hp)).ne')

/-- Interpolate a radial-plus-angular cometric family. -/
public def interpolate (b d : ℝ) (q : ℕ → Cometric E) : CometricFamily E :=
  fun N t => t • q N + interpolationWeight b d N t • (q N - initialWeight d N • q 0)

section
variable (b d : ℝ) (q : ℕ → Cometric E)

public lemma interpolate_one (N : ℕ) : interpolate b d q N 1 = q N := by
  simp [interpolate, interpolationWeight]

public lemma interpolate_zero (N : ℕ) : interpolate b d q N 0 = 0 := by
  simp [interpolate, interpolationWeight]

public lemma interpolate_initial (t : ℝ) : interpolate b d q 0 t = t • q 0 := by
  simp [interpolate, initialWeight]

public lemma interpolate_trivial (N : ℕ) (t : ℝ) : interpolate 0 d q N t = t • q N := by
  simp [interpolate, interpolationWeight]

public lemma interpolate_pull (L : F →L[ℝ] E) :
    (interpolate b d q).pull L = interpolate b d (fun N => (q N).pull L) := by
  funext N t
  simp only [interpolate, CometricFamily.pull, Cometric.pull, Cometric.push_add, Cometric.push_smul, Cometric.push_sub]

end

public lemma interpolate_eq {b d a : ℝ} {v : E} {q : ℕ → Cometric E} {R A : Cometric E}
    (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hq : ∀ N, q N = ((1 + N * d) ^ 2)⁻¹ • R + Real.exp (2 * N * b) • A)
    (hA : A = a • Cometric.rankOne v) :
    interpolate b d q = CometricFamily.backgroundTerm R d + CometricFamily.backgroundTerm A 0 + CometricFamily.exponentialTerm v a b := by
  funext N t
  have h : q N - initialWeight d N • q 0 = (Real.exp (2 * N * b) - initialWeight d N) • A := by
    have h0 : q 0 = R + A := by simp [hq]
    rw [h0, hq]
    unfold initialWeight
    module
  unfold interpolate
  rw [h, smul_smul, interpolationWeight_mul hb hd, hq, hA]
  simp only [Pi.add_apply, CometricFamily.backgroundTerm, CometricFamily.exponentialTerm, mul_zero, add_zero, one_pow, div_eq_mul_inv]
  module

end Yamabe.LowerBound.CuspStretch

end

end OAI
