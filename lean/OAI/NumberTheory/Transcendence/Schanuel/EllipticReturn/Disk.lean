module

public import OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Tile

/-!
Return disks with controlled modular lambda values.
-/

@[expose] public section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn

open UpperHalfPlane Return Metric Real
open scoped MatrixGroups

/-- Return disk landing near a prescribed target (modulo deck),
with brush, tile and depth bounds. Also controls λ-values near,
yet punctured around, the target. -/
structure ReturnDisk (l : ℍ → ℂ) (S : Set SL(2, ℤ)) (H Y δ : ℝ)
    (a b : CompactRegion) (p : BoundaryRotation Deck) extends TileReturn S H Y δ a b p where
  avoids (z : ℂ) (hz : z ∈ closedBall 0 1) : exp (-5*H) ≤ ‖l (τ z) - l a‖
  near (z : Circle) (hz : q z < 1/2) : ‖l (τ z) - l a‖ ≤ exp (-4*H)
  analytic : AnalyticOnNhd ℂ (fun z => l (τ z)) (closedBall 0 1)

/-- Trips available with prescribed starting λ-value;
and nonvacuous tile-return geometry for every pair. -/
structure HasReturnDisks (l : ℍ → ℂ) (S : Set SL(2, ℤ)) (H Y δ : ℝ) : Prop where
  trip (a b : CompactRegion) (w : ℂ)
      (hw : ‖w - l b‖ ≤ exp (-2*H))
      (hd : exp (-3*H) ≤ ‖w - l a‖) :
      ∃ p, ∃ t : ReturnDisk l S H Y δ a b p, l (t.τ 0) = w
  nonempty (a b : CompactRegion) : ∃ p, Nonempty (TileReturn S H Y δ a b p)

/-- Trips can be made at large scales, with linear budget once the mean
penalty tolerance is fixed, and a fixed finite set of tile corrections. -/
def ReturnDisksAtScale : Prop :=
  ∀ l : ℍ → ℂ, Lambda l →
    ∃ S : Set SL(2, ℤ), S.Finite ∧ 1 ∈ S ∧
      ∀ δ > 0, ∃ L ≥ 1, ∀ H ≥ L, ∀ Y ≥ L*H, HasReturnDisks l S H Y δ

end OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn
