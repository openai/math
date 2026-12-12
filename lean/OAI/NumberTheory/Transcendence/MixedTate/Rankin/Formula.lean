module

public import OAI.NumberTheory.Transcendence.MixedTate.Rankin.Defs
public import OAI.NumberTheory.Transcendence.MixedTate.Rankin.Petersson
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! # Analytic newform L series and Rankin--Selberg regulator: specifications -/

@[expose] public section
noncomputable section

open scoped ComplexConjugate MatrixGroups
open CongruenceSubgroup UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.MixedTate.Rankin

open _root_.OAI.NumberTheory.Transcendence.MixedTate.Modular MeasureTheory

/-- Absolute convergence range and nonvanishing. -/
class LValues : Prop where
  summable (f : Newform) (s : ℂ) (hs : 2 ≤ s.re) : LSeriesSummable f.a s
  ne_zero (f : Newform) (n : ℕ) (hn : 2 ≤ n) : f.L n ≠ 0

/-- Identification of the completed function and the root number. -/
class LEquation : Prop where
  fe : ∃ Λ : Newform → ℂ → ℂ,
    (∀ f, Differentiable ℂ (Λ f)) ∧
    (∀ f (s : ℂ), 2 ≤ s.re →
      Λ f s = ((Real.sqrt f.level / (2*Real.pi) : ℝ) : ℂ) ^ s *
        Complex.Gamma s * LSeries f.a s) ∧
    (∀ f s, Λ f s = f.w * Λ f.bar (2 - s))

/-- The regulator integral kernel (against *hyperbolic* volume). -/
def integrand (m : ℕ) (f : Newform) {M : ℕ} (q : ℕ) (u a : ZMod M) (z : ℍ) : ℂ :=
  contracted m u (u*a) z * conj (eis m (u*a) (u*q) z) * f z * (z.im : ℂ)^2

/-- The integral appears with orientation `dbar z ∧ dz = 2i dx dy`. -/
class RankinSpec : Prop where
  formula (m : ℕ) (f : Newform) (hN : 2 ≤ f.level)
    {M : ℕ} (hM : 5 ≤ M) (q : ℕ) (hq : q.Prime) (h : M = f.level * q)
    (u a : ZMod M) (hu : IsUnit u) (ha : IsUnit a) (ha1 : (a.val : ZMod f.level) = 1)
    (F : SiegelDomain (Gamma1 M)) :
    IntegrableOn (integrand m f q u a) F.carrier ∧
    2 * Complex.I * (∫ z in F.carrier, integrand m f q u a z) =
      (f.eps u.val)⁻¹ * (M : ℂ)^(m+2) / ((m:ℂ)+1) *
        f.L (m+2) * (f.J a - f.J (1 : ZMod M) + (-1:ℂ)^m * (f.J (-a) - f.J (-1 : ZMod M)))

end OAI.NumberTheory.Transcendence.MixedTate.Rankin
