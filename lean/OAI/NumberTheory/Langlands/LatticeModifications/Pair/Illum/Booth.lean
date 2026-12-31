module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Cashier
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Paid
public import OAI.NumberTheory.Langlands.LatticeModifications.Salad
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Shore
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Cashiers on display
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

open Salaire

variable {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight}
  {U : UFrame I} {m : f.records I} {F : Face}
variable {c : Seal.Mode} {k : ℚ} {τ : XP.Narrow (f.years I)}

namespace StarFinder
variable (s : StarFinder f U F m c)

@[instance_reducible]
def cashier : Cashier s.focus where
  berth _ := aid _
  via a q h := (rowIso s.bound a q h).hom_inv.symm

lemma actor : s.cashier.actor = Payee.bare (f.years I) U m F c := rfl

end StarFinder

namespace MoonFinder
variable (b : MoonFinder f U F m c τ k)
open Classical in
@[instance_reducible]
def cashier : Cashier b.focus where
  berth p :=
    if h : Valuable (m.station U F) (XP.head F k) p then
      b.ambientView.ι h ≫ₐ ((plank U (f.lamp m)).totalIso _ (b.ambientView.ok h)).inv
    else 0
  via a q h := dite_eq_left (b.glass.valuable a q h)

variable (a : (f.paid U F m c τ k).Seed) (q : (f.paid U F m c τ k).Token)

theorem occupied (h : b.cashier.actor.live a q) :
    (b.cashier.actor.seat a q).range =
      ((τ.office F k m).duo.hi (b.cashier.actor.fee a q)).salad U
        (b.cashier.actor.width a q) (b.cashier.actor.plate a q).box := by
  erw [b.cashier.seat a q h, Mor.range_seq, b.ambientView.room (b.glass.valuable a q h)]
  exact ((plank U (f.lamp m)).totalSub_eq _ (b.ambientView.ok (b.glass.valuable a q h)) _).symm

theorem payload (l : Lens b.focus) (h : (f.paid U F m c τ k).fol.roll.live
    (f.paid U F m c τ k).root q) :
    (l.photo q h).once.range =
      ((τ.office F k m).duo.hi ((f.paid U F m c τ k).fee q)).salad U
        (l.photo q h).w (l.photo q h).box := by
  erw [← b.cashier.once, (l.cells q h).read.hom_epic.range_seq,
    (b.focus.ready.snap _ q h).hom_epic.range_seq, b.occupied _ q h,
    ← (f.paid U F m c τ k).fee_plate q]
  rfl

end MoonFinder

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
