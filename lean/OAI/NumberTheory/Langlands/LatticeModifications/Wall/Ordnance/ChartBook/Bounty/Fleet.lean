module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Purse

/-! # Salary scale for a fleet -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty

open _root_.CategoryTheory DG Lab

variable {R : Roster} {S : Shape R}
  {A : Ordnance S} {σ : Type} [Finite σ]

open Filter Topology
open Venue (Crew mix pool Purse)

variable {I : Type} {U : UFrame I} {V : I → Venue (orthant σ)}
  {b : A.ChartBook σ} {p : ∀ i, b.Bounty (V i)} {T : Tariff}

abbrev group (U : UFrame I) {V : I → Venue (orthant σ)}
    (p : ∀ i, b.Bounty (V i)) : b.Bounty (mix U V) where
  wage x s := pool U V (fun i => (p i).wage x s)

structure Fleet (U : UFrame I) {V : I → Venue (orthant σ)}
    (p : ∀ i, b.Bounty (V i)) (T : Tariff) : Prop where
  crew : Crew U V
  pays : ∀ᶠ i in U.f, (p i).Pays T

namespace Fleet

variable (h : Fleet U p T) {x : A.Rig} (a : b.shelf.Active x)
include h a

theorem funds {y} (hy : (orthant σ).NN y)
    {s t r} (c : (b.q x).dir.Cheap s t r ((b.q x).dir.old.vec y)) :
    ∀ᶠ i in U.f, (V i).Funds (ic y) (T.bill t r) ((p i).wage x s) :=
  h.pays.mono fun _ g => g.funds a hy c

theorem isCharge {s} (hs : (b.q x).dir.Eligible s) :
    ∀ᶠ i in U.f, IsCharge (C := (V i).C.triCat) ((p i).wage x s) :=
  h.pays.mono fun _ g => g.isCharge a hs

theorem purse {s} (hs : (b.q x).dir.Eligible s) :
    Purse U V (orthant σ).base (fun i => (p i).wage x s) :=
  let ⟨_, _, c⟩ := hs.reach a.healthy.valid (orthant σ).unit_pos
  ⟨h.isCharge a hs, _, h.funds a (orthant σ).unit_pos.nn c⟩

theorem purse_y {y} (hy : (orthant σ).NN y)
    {s t r} (c : (b.q x).dir.Cheap s t r ((b.q x).dir.old.vec y)) :
    Purse U V (ic y) (fun i => (p i).wage x s) :=
  ⟨h.isCharge a (c.eligible hy), _, h.funds a hy c⟩

end Fleet
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty
