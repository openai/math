module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Orchard
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Bond backed by a geometric fee

In applications the issuance region Z will be an aperture cone of widths
and slopes x,y. The revenue formula is required everywhere (even negative
slopes), by polynomial extension.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Pillar Set

structure GeoBond {σ : Type} (O : Orchard σ)
    (Z : (σ → ℝ) → ℝ → Prop)
    (D : ℝ) (R : (σ → ℝ) → ℝ → ℝ) (e : O.Fee) : Prop where
  pos : 0 < D
  bounds : ∀ s, e s ∈ Icc 0 D
  mem : e ∈ O.costs
  live {x y} : Z x y → O.Live x (y • e)
  pay (x y) : O.pay x (y • e) = D * (∫ z in (0:ℝ)..y, R x z)
  continuous (x) : Continuous (R x)

end OAI.NumberTheory.Langlands.LatticeModifications
