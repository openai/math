module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.Schwarz
import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSChart
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Half-plane version for the horizontal Schwarz estimate

Translating the disk bound to ℍ. We allow a loss in the constant.
Two short lemmas also in `Normal` (under other names); avoid
importing proofs into statement-side modules.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds

open Filter Matrix OAI.NumberTheory.Transcendence.MumfordTate.Spec OAI.NumberTheory.Transcendence.MumfordTate.H.VHS Topology
open scoped Matrix.Norms.Frobenius

variable {n : Type} [DecidableEq n] [Fintype n] {B : Pairing n}
variable {F : ℂ → Filtration n} {p : n → ℤ} {g : Gauge n} {φ : ℂ → ℂ} {z : ℂ}

theorem Ortho.comp_at (hg : Ortho B F p g (φ z)) (h : AnalyticAt ℂ φ z) :
    Ortho B (F ∘ φ) p (g ∘ φ) z :=
  ⟨h.continuousAt.eventually hg.frames, hg.smooth.comp _ (h.contDiffAt.restrict_scalars ℝ)⟩

theorem Ortho.flat_comp_at (hg : Ortho B F p g (φ z)) (h : AnalyticAt ℂ φ z) (v : ℂ) :
    flat (g ∘ φ) z v = flat g (φ z) (v * deriv φ z) := by
  have d := hg.smooth.differentiableAt (by decide)
  have d' := (d.hasFDerivAt.comp z
    (h.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ)).fderiv
  unfold flat
  exact congrArg (fun L : ℂ →L[ℝ] Mat n => ((g (φ z))⁻¹).val * L v) d'

theorem Bound.half {C : ℝ} (h : Bound n C)
    (hf : ∀ w : ℂ, 0 < w.im → B.Positive (F w) ∧ Horizontal F w)
    (hz : 0 < z.im) (hg : Ortho B F p g z) (v : ℂ) :
    ‖theta p g z v‖ + ‖psi p g z v‖ ≤ (2 * C) * (‖v‖ / z.im) := by
  let φ (t : ℂ) := z + t * z.im
  have a (t) : AnalyticAt ℂ φ t := by unfold φ; fun_prop
  have d : Disk B (F ∘ φ) := by
    intro t ht
    have hi : 0 < (φ t).im := by
      have : -1 < t.im := (abs_lt.mp ((Complex.abs_im_le_norm t).trans_lt ht)).1
      have hh := mul_lt_mul_of_pos_right this hz
      simp only [φ,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
      linarith
    exact ⟨(hf _ hi).1, (hf _ hi).2.comp (a _)⟩
  have e : φ 0 = z := by simp [φ]
  have der : deriv φ 0 = z.im := by
    simp [φ]
  rw [←e] at hg
  have b := h d (hg.comp_at (a _)) (v / z.im)
  unfold psi theta at b
  rw [hg.flat_comp_at (a _), der, div_mul_cancel₀ _ (by exact_mod_cast hz.ne'),
    e, norm_div, Complex.norm_real, Real.norm_of_nonneg hz.le] at b
  exact b.trans_eq (by ring)

end OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds
