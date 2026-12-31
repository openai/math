module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Plain
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Torches.Bill
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Monocle

/-! # Paid focus -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


open DG
variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {F : Face} {m : f.records I} {c : Seal.Mode}
variable {a : ℚ} {t : XP.Narrow (f.years I)}
local notation "X₀" => f.bare U F m c



@[instance_reducible]
def Starlight.paid (f : Starlight) (U : UFrame I) (F : Face) (m : f.records I) (c : Seal.Mode)
    (t : XP.Narrow (f.years I)) (a : ℚ) : Objective (f.years I) U F m where
  D := ℚ
  ι := Option F
  head := XP.head F a
  orders := (t.decree U F a m).toOrders
  reader := (t.bill U F a m).reader
  c := c

local notation "X₁" => f.paid U F m c t a
example : (X₁).venue = t.venue U F a m c := rfl

structure MoonFinder (f : Starlight) (U : UFrame I) (F : Face) (m : f.records I) (c : Seal.Mode)
    (t : XP.Narrow (f.years I)) (a : ℚ) where
  glass : (f.paid U F m c t a).fol.Monocle (t.office F a m)
  ready : (coinEye _ glass.liner).Ready

namespace MoonFinder
variable (b : MoonFinder f U F m c t a)

abbrev focus (b : MoonFinder f U F m c t a) : Focus X₁ :=
  ⟨b.glass.liner,b.ready⟩

abbrev ambientView := b.glass.v


end MoonFinder

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
