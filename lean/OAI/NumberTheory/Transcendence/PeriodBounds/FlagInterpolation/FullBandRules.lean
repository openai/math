module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Defs

/-!
# Full-pad rules

Some rules for Estimates L3a, including scalars and triangular operations.
Also collects explicit Maxwell/product/lattice facts.
Use together with E8 for other rules (nested restrictions, representations, ...).
Much is a straight recall; e.g. the FullBand shear API taking Maxwell scalar
rules as input.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open Filter Matrix LimitStates

section

variable [Digit] [Arena.Facts]

structure FullRules {Ω : Type} (B : Batch Ω) (t : Therm)
    (I : Type) [Fintype I] [DecidableEq I] : Prop where
  scalar (x : ComplexBand B t I) (mx : x.Maxwell) (z : Ω → ℂ)
      (nz : ∀ᶠ i in B.U, z i ≠ 0)
      (hz : B.eval (fun i => Real.log ‖z i‖) ≤ 0) :
    x.wire (fun i => z i • 1) ≤ x
  triangular (x y : ComplexBand B t I) (z : Ω → ℂ)
      (nz : ∀ᶠ i in B.U, z i ≠ 0) :
    (x.ctensor y).wire (fun i => Matrix.fromBlocks 1 0 (z i • 1) 1) = x.ctensor y ↔
      x.wire (fun i => z i • 1) ≤ y
  order {x y : ComplexBand B t I} (h : x ≤ y) :
    x.length ≤ y.length ∧ (y.length ≤ x.length → x = y)
  via (x y : ComplexBand B t I) :
    x.D y = (x ⊔ y).length - y.length ∧
    x.D y = x.length - (x ⊓ y).length
  lattice {x y : ComplexBand B t I} (mx : x.Maxwell) (my : y.Maxwell) :
    (x ⊓ y).Maxwell ∧ (x ⊔ y).Maxwell
  action (g : Ω → Matrix I I ℂ) (u : ∀ᶠ i in B.U, IsUnit (g i))
      (x : ComplexBand B t I) (mx : x.Maxwell) :
    (x.wire g).Maxwell
  reflection (x y : ComplexBand B t I) :
    x.conj.conj = x ∧
    (x ⊓ y).conj = x.conj ⊓ y.conj ∧
    (x ⊔ y).conj = x.conj ⊔ y.conj ∧
    (x.Maxwell → x.conj.Maxwell)
  mirror (g : Ω → Matrix I I ℂ) (u : ∀ᶠ i in B.U, IsUnit (g i))
      (x : ComplexBand B t I) :
    (x.wire g).conj = x.conj.wire (fun i => (g i).map (starRingEnd ℂ))
  tensors {J : Type} [Fintype J] [DecidableEq J]
      (x x' : ComplexBand B t I) (y y' : ComplexBand B t J) :
    (x.ctensor y).length = x.length + y.length ∧
    (x.ctensor y).D (x'.ctensor y') = x.D x' + y.D y' ∧
    x.ctensor y ⊓ x'.ctensor y' = (x ⊓ x').ctensor (y ⊓ y') ∧
    x.ctensor y ⊔ x'.ctensor y' = (x ⊔ x').ctensor (y ⊔ y') ∧
    (x.Maxwell → y.Maxwell → (x.ctensor y).Maxwell)
  stack (f : I → ComplexBand B t Unit) (mx : ∀ i, (f i).Maxwell) :
    (FullBand.cfamily f).Maxwell
  reflect_stack (f : I → ComplexBand B t Unit) :
    (FullBand.cfamily f).conj = FullBand.cfamily (fun i => (f i).conj)
  conj_dial (x : ComplexBand B t I) (s) : (x.dial s).conj = x.conj.dial s

end

class FullBandDefects : Prop extends Arena.Facts where
  defect [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}
      {I : Type} [Fintype I] [DecidableEq I]
      (x : ComplexState A t I) (mx : x.Maxwell) (l : x.Localized)
      (z : ℂ) (nz : z ≠ 0) :
    ((x.wire (z • 1)).D x).toReal =
      Nat.card (I × Bool) * t.width / 2 * Real.log (1 + ‖z‖ ^ 2) ∧
    x.wire (z • 1) = x.dial (- Real.log ‖z‖) ∧
    (‖z‖ = 1 → x.wire (z • 1) = x)
  rules [Digit] {Ω : Type} (B : Batch Ω) [B.VanishingBatch] (t : Therm)
      (I : Type) [Fintype I] [DecidableEq I] :
    FullRules B t I

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
