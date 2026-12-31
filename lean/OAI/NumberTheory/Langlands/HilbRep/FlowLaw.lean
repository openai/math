module

public import OAI.NumberTheory.Langlands.HilbRep.Integrate
public import OAI.NumberTheory.Langlands.Schatten.Basic
public import OAI.Analysis.Langlands.FourierDefs
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Spectrum and trace laws for a flow, Paper 2 Thm. 1.3.1
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HilbRep

open Analysis.Langlands

open Complex
open scoped ContDiff

variable (V : HilbRep (Multiplicative ℝ)) (w : ℝ)

/-- Frequency space for weight `w` (exponent w + it). -/
abbrev lineSpace (t : ℝ) := V.exponent (w + I * t)

/-- Multiplicity in that normalization. -/
def lineDim (t : ℝ) : ℕ := Module.finrank ℂ (V.lineSpace w t)

/-- Hilbert sum decomposition on a vertical line, and the frequency bound.
No separate weight (`HasWeight`) assumption needed for the generator and trace. -/
structure PureSpectrum : Prop where
  sum : IsHilbertSum ℂ _ fun t => (V.lineSpace w t).subtypeₗᵢ
  finite (t : ℝ) : FiniteDimensional ℂ (V.lineSpace w t)
  count : ∃ C : ℝ, ∀ T : ℝ, ∀ s : Finset ℝ, (∀ t ∈ s, |t - T| ≤ 1) →
    (∑ t ∈ s, (V.lineDim w t : ℝ)) ≤ C * Real.log (2 + |T|)

/-- Trace formula for this grade. -/
structure SmoothLaw : Prop where
  traceClass {h : ℝ → ℂ} : ContDiff ℝ ∞ h → HasCompactSupport h →
    Schatten.IsTraceClass (V.integrate h)
  trace {h : ℝ → ℂ} : ContDiff ℝ ∞ h → HasCompactSupport h →
    HasSum (fun t => (V.lineDim w t : ℂ) * laplace h (w - 1/2 + I * t))
      (Schatten.trace (V.integrate h))

variable {V w} in
/-- Self-adjoint frequency operator and generator identification on its maximal domain. -/
def PureSpectrum.HasGenerator (h : V.PureSpectrum w) : Prop :=
  let e := h.sum.linearIsometryEquiv
  ∃ D : V →ₗ.[ℂ] V, IsSelfAdjoint D ∧
    (∀ x, x ∈ D.domain ↔ Summable fun t => t^2 * ‖e x t‖^2) ∧
    (∀ (x : D.domain) t, e (D x) t = (t : ℂ) • e x t) ∧
    (∀ x y, HasDerivAt (fun s : ℝ => V.ρ (.ofAdd s) x) y 0 ↔
      ∃ hx : x ∈ D.domain, y = (w : ℂ) • x + I • D ⟨x, hx⟩)

/-- The spectral laws of P2. -/
structure FlowLaw : Prop extends PureSpectrum V w, SmoothLaw V w where
  generator : toPureSpectrum.HasGenerator

end OAI.NumberTheory.Langlands.HilbRep
