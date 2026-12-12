module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Transverse

/-!
# Signed edges on restricted bands

Recording explicitly that interpolation passes to the restricted
values, when retaining edge length. §G7.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Grid

open LimitStates Metric OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped Alphabet

namespace Turret

variable [Digit] [Arena.Facts] {α : Type} {B : Batch α} {t : Therm}

/-- On a family of parameter disks f. The pad W center is an object,
restricting it gives the same object as centering the restrictions,
and also the interpolation test holds after restriction. -/
def Broadcast (p q : ComplexBand B t Unit)
    (x y : ComplexBandFamily B t Unit) (J : α → Region) (f : α → ℂ → ℂ) : Prop :=
  ∃ (u : ∀ i, C(Circle, ComplexState (B.arena i) t Bool))
    (v : ∀ i, C(Circle, B.arena i (Labels ((J i).all (Bool × Bool)))))
    (a : ComplexBand B t Bool),
    (∀ i z, u i z = (x i).graphValue (y i) (f i z)) ∧
    (∀ i z, v i z = (u i z).restrict _) ∧
    BandFamily.Shows (fun i => wCenter (u i)) a ∧
    Raw.Shows (fun i => wCenter (v i)) (a.onBand J) ∧
    ((p.graph q (fun i => f i 0)).onBand J).sq (a.onBand J) = 0

end Turret

class Turret : Prop extends Arena.Facts where
  localize [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}
      {x y : ComplexState A t Unit} (loc : (pair x y).Localized) {R : ℝ} (pos : 0 < R) :
    ∃ b, ∀ z : ℂ, ‖z‖ ≤ R → (x.graphValue y z).Close b 1

  restricted [Digit] {α : Type} {B : Batch α} [B.VanishingBatch] {t : Therm}
      {p q : ComplexBand B t Unit} {s : Bool} {J : α → Region}
      (hp : p.Maxwell) (hq : q.Maxwell) (le : p ≤ q) (loc : p.Local q)
      (sign : p.Signed s q) (res : p.Resolved q J) :
    (p.twins p).Resolved (q.twins q) J ∧
    ∀ {x y}, BandFamily.Shows x p → BandFamily.Shows y q →
      ∀ R > 0, ∀ f : α → ℂ → ℂ, (∀ i, Disc s (f i)) →
        (∀ i, Set.MapsTo (f i) (closedBall 0 1) (closedBall 0 R)) →
        Turret.Broadcast p q x y J f

end OAI.NumberTheory.Transcendence.PeriodBounds.Grid
