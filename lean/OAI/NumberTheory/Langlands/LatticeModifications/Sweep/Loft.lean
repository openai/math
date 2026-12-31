module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Pipe
public import OAI.NumberTheory.Langlands.Fare

/-!
# Probe attic: tracking fares over possibly incomplete prices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Probe Lab

variable [PricingAPI] {C : DGCat.{0}} [Stable C]

/-- The probe fare over a price, computed through any display with complete target
(defined arbitrarily in case none exist). -/
def loft (P : Price C.triCat) (d : ℕ) (z : ℍ) (v : (axle d C).Obj) : Fare :=
  Classical.epsilon fun a =>
    ∀ {E : DGCat.{0}} [Stable E] (D : Drum E) (f : C ⟶ E), f.Shows P D.P 1 →
      a = (D.sound d z).fare ((pipe d f).obj v)

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
