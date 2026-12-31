module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Gear
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Focus
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Currency
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Receive
public import OAI.NumberTheory.Langlands.LatticeModifications.Sightline

/-! Gears for lamps -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open DG _root_.CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


open Probe

variable {σ : Type} {d : σ → ℕ}

namespace Gear

variable {C : DGCat.{0}} {M : Metal}

abbrev strip (j : Light C M d) (t : Line ℚ d) :=
  (ofMap j).seq (ofStrict (vert _ ((spec ℚ d).corner t)))

variable {ι : Type}

/-- Viewer on a Studio packet. -/
abbrev studio (U : Studio ι) (L : Lab ι) (m : Seal.Mode) (Y : Mint U.heart)
    (p : U.test.Packet) :=
  (ofMap (U.look Y L m)).seq (ofStrict (U.test.atPacket _ p))

end Gear

variable {H J : Heart}

/-- Display of changing metal. Comes with a choice of comparison
on zeroth cohomology to make it convenient to *read* a morphism.
In particular this tells us it has the right action on the coefficient heart. -/
structure Postage (Y : Mint H) (Z : Mint J) (V : AF H.C J.C) where
  send : Gear Y.metal.C Z.metal.C
  showprice : send.code.Shows Y.metal.price Z.metal.price 1
  fee : AI (Y.H0.seq V) (send.ac.seq Z.H0)

variable {Y : Mint H} {Z : Mint J} {V : AF H.C J.C}

abbrev Currency.pays {y : Y.Tails} {z : Z.Tails} (c : Currency y z V) : Postage Y Z V :=
  ⟨.ofMap c.post, by simpa only [Gear.code,Gear.ofMap,DMap.mk_rep] using c.shows, c.h⟩



variable {C D : DGCat.{0}}

/-- A comparison with enhancement. -/
structure PrismGel (p : Postage Y Z V)
    (l : Gear C Y.metal.C) (F : Gear C D) (k : Gear D Z.metal.C) where
  iso : l.h ⋙ p.send.h ≅ F.h ⋙ k.h
  gel : Gear.Gel (l.seq p.send) (F.seq k) iso

/-- Its zeroth cohomology reading. -/
def PrismGel.flash [Stable C] [Stable D]
    {p : Postage Y Z V}
    {l : Gear C Y.metal.C} {F : Gear C D} {k : Gear D Z.metal.C}
    (i : PrismGel p l F k) :
    AI ((l.ac.seq Y.H0).seq V) (F.ac.seq (k.ac.seq Z.H0)) :=
  (p.fee.pre l.ac).trans ((aiso i.iso).post Z.H0)


open Emission Supply PIT
variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {F : Face} {m : f.records I}
variable {O : Objective (f.years I) U F m}

variable (f U) in
abbrev Starlight.chest := Heart.step U (f.setting U).H

variable (f U) in
abbrev Starlight.money := (f.chest U).coin

abbrev Focus.gaze (g : Focus O) (p : O.Token) :
    Gear O.venue.C (f.money U).metal.C :=
  .studio O.fol.studio O.L O.c g.gauge.ink p



namespace Starlight
variable (f U)

abbrev bankvault := Db.step U (fun _ => f.E U)
variable [BUP.Law] [U.CI]

abbrev vault := Heart.stepCoin U (fun _ => f.chest U)
lemma vault_tails : (f.vault U).Tails := Heart.stepTails ..

end Starlight


end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
