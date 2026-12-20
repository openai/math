module

public import OAI.NumberTheory.RankCircuits.LT.Arch.Hall
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold

/-!
# Recovering weight-one holomorphicity

Interface; later proved using finite-volume quotient integration.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

open scoped Manifold
open UpperHalfPlane

/-- Holomorphicity at weight one from a family of explicit
archimedean convolution equations. -/
class Zenith : Prop where
  rise (v : Spot ℚ none) (f : GL2 (Ade ℚ) → ℂ) (cf : Continuous f)
      (bd : ∃ C, ∀ g, ‖f g‖ ≤ C)
      (left : ∀ γ g, f (Ade.diagG γ * g) = f g)
      (odd : ∀ g, f (g * scalar (v.place.postU (-1))) = -f g)
      (center : ∀ z : v.Fˣ, 0 < v.real v.deg_rat z →
        ∀ g, f (g * scalar (v.place.postU z)) = f g)
      (fixed : ∀ h : Knob, (h.ade v).act f = f)
      (a : GL2 (Ade ℚ)) :
    ∃ F : ℍ → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F ∧
      ∀ g : GL2 ℝ, 0 < (det g:ℝ) →
        f (a * v.place.postG (GL2.map (algebraMap ℝ v.F) g)) =
          (Real.sqrt (det g:ℝ) : ℂ) / (g.c * Complex.I + g.d) * F (g.toGL • UpperHalfPlane.I)

end Arch
end OAI.NumberTheory.RankCircuits.LT
