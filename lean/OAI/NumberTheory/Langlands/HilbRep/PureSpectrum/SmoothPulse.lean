module

public import OAI.NumberTheory.Langlands.HilbRep.IntegrablePulse
import OAI.NumberTheory.Langlands.Schatten.BlockFinite
import OAI.Analysis.Langlands.AngularSchwartzTransform
import OAI.Analysis.Langlands.SchwartzNorm
import OAI.Analysis.Langlands.WindowSum

/-! # Trace formula on smooth or absolutely summable Laplace tests -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HilbRep.PureSpectrum

open Analysis.Langlands

open _root_.MeasureTheory Complex
open scoped ContDiff

variable {V : HilbRep (Multiplicative ℝ)} {w : ℝ} (p : V.PureSpectrum w) {h : ℝ → ℂ}

include p

theorem trace_of_summable
    (hi : LaplaceIntegrable h (w - 1/2))
    (hs : Summable (fun t => (V.lineDim w t : ℂ) * laplace h (w - 1/2 + I * t))) :
    V.Admits h ∧ Schatten.IsTraceClass (V.integrate h) ∧
      HasSum (fun t => (V.lineDim w t : ℂ) * laplace h (w - 1/2 + I * t))
        (Schatten.trace (V.integrate h)) := by
  have a := (weight_of_lines p).admits hi
  have := p.finite
  have eig (t : ℝ) (v : V.lineSpace w t) :
      V.integrate h v = laplace h (w - 1/2 + I * t) • (v : V) := by
    rw [a.eigen v.property, show (w : ℂ) + I * t - 1 / 2 = w - 1/2 + I * t by ring]
  have t := (Schatten.isTraceClass_scalar_iff p.sum eig).mpr hs
  exact ⟨a, t, Schatten.trace_scalar p.sum eig t⟩

open scoped SchwartzMap

-- As for the middle spectrum (m_summable_schwartz).
private theorem summableSchwartz (f : 𝓢(ℝ, ℂ)) :
    Summable (fun t => (V.lineDim w t : ℂ) * f t) := by
  obtain ⟨_, cnt⟩ := p.count
  have sum : Summable (fun t => (V.lineDim w t : ℝ) * (1 + |t|) ^ (-(2 : ℝ))) :=
    summable_of_window (t := id) one_lt_two (fun _ => by positivity) cnt
  apply (sum.mul_right (2 ^ 2 * schwartzBound 2 f)).of_norm_bounded
  intro t
  rw [norm_mul, Complex.norm_natCast, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Real.rpow_neg (by positivity), Real.rpow_two, le_inv_mul_iff₀ (by positivity)]
  simpa using one_add_le_schwartzBound (le_refl 2) (Nat.zero_le _) f t

private theorem summable_ang {g : ℝ → ℂ} (hc : HasCompactSupport g) (gd : ContDiff ℝ ∞ g) :
    Summable (fun t => (V.lineDim w t : ℂ) * angFT g t) :=
  p.summableSchwartz (angFTCLM (hc.toSchwartzMap gd))

private theorem decay (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    LaplaceIntegrable h (w - 1/2) ∧
    Summable (fun t => (V.lineDim w t : ℂ) * laplace h (w - 1/2 + I * t)) := by
  let g (x : ℝ) := exp ((w - 1/2) * x) • h x
  have gd : ContDiff ℝ ∞ g := (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp.smul hh
  have gc : HasCompactSupport g := hc.mul_left (f := fun x : ℝ => exp ((w - 1/2) * x))
  refine ⟨gd.continuous.integrable_of_hasCompactSupport gc, ?_⟩
  refine (p.summable_ang gc gd).congr (fun t => congrArg (_ * ·) ?_)
  rw [add_comm]
  exact laplace_exp_smul _ _ _

theorem smoothPulse : V.SmoothLaw w where
  traceClass hh hc :=
    let s := p.decay hh hc
    (p.trace_of_summable s.1 s.2).2.1
  trace hh hc :=
    let s := p.decay hh hc
    (p.trace_of_summable s.1 s.2).2.2

end OAI.NumberTheory.Langlands.HilbRep.PureSpectrum
