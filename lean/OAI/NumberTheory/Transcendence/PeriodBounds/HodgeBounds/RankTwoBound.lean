module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Pages
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.Tariff

/-!
# Rank-two payout seam

*Arithmetic estimates* Lemma G.10. This file: interface `RankTwoBound`. Takes a capped
low-price field whose base point is split, with a loop monodromy
having the specified off-diagonal rank.

`hot` denotes the choice of *baseline*; the conditioning anchor for
the two components is the opposite choice. Distances in D units.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration
open OAI.NumberTheory.Transcendence.Schanuel.Circuit Arena SurfaceMetric Filter
open scoped UpperHalfPlane

variable [Digit]

def across (t : Therm) (hot : Bool) : ℝ := cond hot t.l t.u

/-- Payout, with a predicate describing the allowable thermal data
as an argument. -/
def RankTwoBound (thermal : Arena → ℝ → Prop) : Prop :=
  ∀ {U : TopologicalSpace.Opens ℂ} {p : ℍ → U},
  (SetLike.coe U)ᶜ.Finite → 2 ≤ (SetLike.coe U)ᶜ.ncard → Fleet .hyp p →
  ∀ (γ : deck p) (w : ℍ) (I : Type) [Fintype I] [DecidableEq I] (t : Therm)
    (N : ℕ) (D : ℝ),
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ k in atTop, ∀ {A : Arena}, thermal A k →
    ∀ {X : Type} [Alphabet X] [AddCommGroup X], width X ≤ D * Real.log k →
    ∀ (f : ℍ → A (X × X)) (ρ : deck p →* Equiv.Perm (X × X)),
      (∀ γ x y, ρ γ (x+y) = ρ γ x + ρ γ y) →
      (∀ γ : deck p, ∀ z, f (γ.val z) = run (ρ γ) (f z)) →
      (∀ z, Caps t.l t.u (f z)) →
      LipschitzWith (Real.exp (D*k)).toNNReal f →
      A.price p f ≤ δ * (Real.log k / k) →
    ∀ (K : Region) (m : X ≃ (I → Word K) × Unit) (e : X ≃ (I → Word K))
      (hot : Bool),
      AnnularComparison.Made hot K m e (ρ γ) N → AnnularComparison.Made hot K m e (ρ γ)⁻¹ N →
    ∀ {y x : A X}, Caps t.l t.u y → Caps t.l t.u x →
      f w = y ⊠ x →
      dist x (A.anchor X (across t hot)) ≤ δ * √(Real.log k) →
      dist y (A.anchor X (across t hot)) ≤ ε * √(Real.log k)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration
