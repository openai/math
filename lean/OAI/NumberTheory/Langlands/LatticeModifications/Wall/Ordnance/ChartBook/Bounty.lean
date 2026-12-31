module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Leg
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Funds

/-!
# Wages at a venue

A chart book pays stamps as a function of objects. We want each
script's reading to be a charge (additive in objects), bounded by
the width tariff up to the boundary of eligibility.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook

open _root_.CategoryTheory DG Lab

variable {R : Roster} {S : Shape R}
  {A : Ordnance S} {σ : Type} [Finite σ]

structure Bounty (b : A.ChartBook σ) (V : Venue (orthant σ)) where
  wage : (x : A.Rig) → b.shelf.Script x → V.C.Obj → ℂ

namespace Bounty

variable {b : A.ChartBook σ} {V : Venue (orthant σ)}
    (p : b.Bounty V)

abbrev stamp (X : V.C.Obj) : b.Stamp := fun x s => p.wage x s X

structure Stable (T : Tariff) : Prop where
  funds {x} : b.shelf.Active x →
    ∀ ⦃y⦄, (orthant σ).NN y →
    ∀ ⦃s t r⦄, (b.q x).dir.Cheap s t r ((b.q x).dir.old.vec y) →
      V.Funds (ic y) (T.bill t r) (p.wage x s)
  isCharge {x} : b.shelf.Active x →
    ∀ ⦃s⦄, (b.q x).dir.Eligible s →
      IsCharge (C := V.C.triCat) (p.wage x s)
  blend {x} : b.shelf.Active x →
    ∀ ⦃s t w z⦄, (b.q x).dir.Eligible s → (b.q x).dir.Eligible t →
    (b.q x).dir.Eligible w → (b.q x).desk.Blend s t z w →
      p.wage x s = p.wage x t + z • p.wage x w

structure Pays (T : Tariff) : Prop extends p.Stable T where
  self (X) : b.FromBelow b Eq LinearMap.id 1 (p.stamp X) (p.stamp X)

def Calm : Prop := ∀ X, Shelf.Stamp.Calm (p.stamp X)

end Bounty
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook
