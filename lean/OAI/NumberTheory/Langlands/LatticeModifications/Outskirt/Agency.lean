module

public import OAI.NumberTheory.Langlands.LatticeModifications.Outskirt.Relay
public import OAI.NumberTheory.Langlands.LatticeModifications.Outskirt.Money
public import OAI.NumberTheory.Langlands.LatticeModifications.Jump
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Capital
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.ZephyrMark

/-!
# Relay across a mirror appointment

`Agency`: exact specialization of grade-object subobjects and insertion.

Given a viable appointment P and valid rank deck, and a mirror (rank dress
on P's donor), we relay across their two markets. This is yearwise,
simultaneously on all plain words of the tray; a.e.:

* We have a way (`g`) to transport grade-object cuts from seat to mirror.
  It realizes exactly the `glare` embedding when read back through the bill.
* It's a relay (`Works`) with fixed seat insertion coins (no dependence
  on which donor or mirror), simultaneously for all high plates (at
  any seat opals ↔ at projected mirror opals). Again no error; we can
  push *any* cut through the insertion and the square commutes exactly.

We use the literal projection of the Records (`P.project`) and of the
opals (`P.gift`). The high plates below are definitionally
`((seat.lights o I).duo f q m).hi z`, independently of face `f`
and rate `q`. We're not claiming the pulses are cleared on any face;
this lemma doesn't depend on clearance.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Outskirt

open ArithmeticIntersections Arith Solo Supply Filter PIT
open scoped Ac

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] {W : Palace S} {I : Type}

section
variable (x : Seat W) (m : (x.script.theme I).Records)

abbrev purse : Cash ((x.years I).machine m) :=
  fun i => money x.actor (m i)

abbrev upper (o : x.Opals) (z : ℚ) : Plate ((x.years I).lamp m) :=
  fun i => KH.high x.tailor () W.shop o (m i) z

end

structure Paired (P : Pulp W) (m : (P.seat.script.theme I).Records) (y : P.Suit)
    (v : Cash (((P.mirror y).seat.years I).machine (P.project m)))
    (g : Maps ((P.seat.years I).lamp m)
      (((P.mirror y).seat.years I).lamp (P.project m)))
    (i : I) : Prop where
  bill {A} : A ⊆ (m i).tray.kit.tokens → A.Plain → ∀ a,
    P.glare y ((KH.changeBill P.seat.tailor () W.shop (m i) A).pull a) =
      (KH.changeBill (P.mirror y).seat.tailor () W.shop (P.project m i) A).pull (g i A a)
  works (o z) : Works (purse P.seat m) v g (upper P.seat m o z)
    (upper (P.mirror y).seat (P.project m) (P.gift o) z) i (m i).tray.kit

structure Agency (W : Palace S) : Prop where
  pairs {I : Type} {U : UFrame I} {P : Pulp W} {f : Face}
      {d : Deck U} {m : (P.seat.script.theme I).Records} :
    P.Viable → P.RankDeck f d m → ∀ y : P.Suit,
      ∃ v g, ∀ᶠ i in U.f, Paired P m y v g i

end OAI.NumberTheory.Langlands.LatticeModifications.Outskirt
