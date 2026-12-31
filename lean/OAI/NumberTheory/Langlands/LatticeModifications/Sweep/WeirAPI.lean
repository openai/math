module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Kite

/-!
# Uniform toll extraction at bare cost
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Probe
variable [PricingAPI] [RoofLaw]

/-- At each X tick. Constants make no use of kites, calibrated
on the expense of T at a few high ticks. -/
class WeirAPI : Prop where
  source (d : ℕ) (x lo : ℚ) :
    ∃ L : Finset ℚ, (∀ y ∈ L, lo < y) ∧
      ∀ c : ℝ, ∃ C : ℝ,
        ∀ {M : Type} {X Y : Dial} {k : Kite M X Y},
        k.Ready d →
        (∀ y ∈ L, ∃ b, k.Sync y b ∧
          (DMap.mk (k.rack.T b).src).Toll (X.price I) (X.price I) c) →
        ∀ b, k.x.Tuned b x →
          (DMap.mk (k.rack.SAt b).src).Toll (X.price I) (Y.price I) C

  target (d : ℕ) {m : Meter} (ok : m.OK) (t x : ℚ) (a : ℝ) {δ : ℝ} (h : 0 < δ) :
    ∃ C : ℝ,
      ∀ {M : Type} {X Y : Dial} {k : Kite M X Y} {r},
      k.Ready d → δ ≤ r → k.Flies d m t a r →
        (∀ b, k.x.Tuned b x →
          (DMap.mk (k.rack.SAt b).tgt).Toll (X.price I) (Y.price I) C) ∧
        (∀ b, k.Sync x b →
          (DMap.mk (k.rack.T b).tgt).Toll (X.price I) (X.price I) C)

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
