module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Acoustic
public import OAI.NumberTheory.Langlands.LatticeModifications.Mint.Tails
public import OAI.NumberTheory.Langlands.Cuts.TExact
import OAI.NumberTheory.Langlands.Price.Display.DisplayReflect
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.AcReassociation
public import OAI.NumberTheory.Langlands.Price.Display

/-!
# Resealing a mint

A complete integral price, with an exact mass-preserving heart
realization of the coefficient category. Seal again on its whole
quiver; the quiver then lifts to another such realization.
Fullness of this new heart embedding isn't needed.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mint
open _root_.CategoryTheory DG
open scoped Ac

variable {H : Heart} (Y : Mint H)

abbrev pad : Lab Empty where
  Pos _ := True
  add _ _ := trivial
  smul _ _ := trivial
  exists_pos := ⟨0,trivial⟩
  isOpen := isOpen_univ

@[instance_reducible]
def coinage : Scene pad where
  seed := ⟨H.C,Mor⟩
  house := { C := Y.metal.C, P := {price := fun _ => Y.metal.price, χ := fun _ => 0} }
  eval := ⟨Y.up.obj,fun f => Y.up.map f⟩

@[instance_reducible] def remelt : Metal where
  C := (Y.coinage.sec .full).C
  price := (Y.coinage.sec .full).P.price 0

abbrev emit := Y.coinage.see .full

abbrev openHeart := Y.coinage.gen .full

variable {Y}
namespace Good

variable (y : Y.Good 1)
include y

lemma ready : Y.coinage.Ready := fun _ _ => y.metal.complete

variable [SealLaw]

lemma display : Y.remelt.price.Display Y.metal.price Y.emit.h :=
  DMap.shows_one.mp ((y.ready.see .full).shows (z := 0) trivial)
attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

def glimpse := (y.ready.comp_see .full).some

lemma melt : Y.remelt.Good where
  integral _ _ h _ g :=
    y.display.high_iff.mp (y.metal.integral _ _ (y.display.high_iff.mpr h) g)
  complete := (y.ready.complete .full (z := 0) trivial).price

def player (X : H.C) : Y.remelt.heart :=
  ⟨Y.openHeart.obj X, y.display.high_iff.mp
    (Y.metal.price.high_iso (Y.lift X).2.1 (Graph.Rep.isoAt y.glimpse X).symm),
    y.display.low_iff.mp
    (Y.metal.price.low_iso (Y.lift X).2.2 (Graph.Rep.isoAt y.glimpse X).symm)⟩

lemma acoustic : Y.coinage.Acoustic .full :=
  ⟨y.ready,fun X Z => ⟨0,trivial,_,(y.player X).2.1,(y.player Z).2.2⟩⟩

lemma tExact : Y.remelt.price.TExact (-1/2) Y.metal.price.toCuts (-1/2) Y.emit.h :=
  ⟨y.display.exact, fun _ g => ⟨y.display.high_iff.mpr g.1,y.display.low_iff.mpr g.2⟩⟩

abbrev assay : AF Y.remelt.heart Y.metal.heart :=
  y.tExact.heart

lemma strict : y.assay.Faithful := by
  intro X Z f g h
  apply Mor.unheart_inj
  rw [← sub_eq_zero]
  exact y.display.short_zero X.2.1 Z.2.2
    (by rw [Functor.map_sub,sub_eq_zero]; exact h)

def ping (X) : IsoA (y.assay (y.player X)) (Y.lift X) :=
  .heart (Graph.Rep.isoAt y.glimpse X)

def play {X Z} (f : Mor X Z) : Mor (y.player X) (y.player Z) :=
  .heart (Y.openHeart.map f)

lemma ping_nat {X Z} (f : Mor X Z) :
    y.assay.map (y.play f) ≫ₐ (y.ping Z).hom =
      (y.ping X).hom ≫ₐ Y.lift.map f :=
  Mor.unheart_inj (y.glimpse.hom.naturality f)

lemma ping_id (X) : y.play (aid X) = aid _ := by
  apply y.strict
  apply (y.ping _).hom_isIso.cancel_right.mp
  rw [y.ping_nat,AF.map_aid,AF.map_aid,Mor.seq_aid,Mor.aid_seq]

lemma ping_seq {X Z W} (f : Mor X Z) (g : Mor Z W) :
    y.play (f ≫ₐ g) = y.play f ≫ₐ y.play g := by
  apply y.strict
  apply (y.ping _).hom_isIso.cancel_right.mp
  rw [ping_nat,AF.map_seq,AF.map_seq,Mor.seq_assoc,ping_nat,raₐ% ping_nat]

lemma ping_add {X Z} (f g : Mor X Z) :
    y.play (f + g) = y.play f + y.play g := by
  apply y.strict
  apply (y.ping _).hom_isIso.cancel_right.mp
  rw [ping_nat,AF.map_add,AF.map_add,Mor.add_seq,Mor.seq_add,ping_nat,ping_nat]

@[instance_reducible]
def reborn : Mint H where
  metal := Y.remelt
  lift := ⟨y.player,y.play,y.ping_id,y.ping_seq,y.ping_add⟩

def bank : AI (y.reborn.lift.seq y.assay) Y.lift := ⟨y.ping,y.ping_nat⟩

lemma mint : y.reborn.Good 1 where
  metal := y.melt
  exact := (y.exact.of_iso y.bank.symm).of_seq y.strict
  pos := one_pos
  mass X := by
    show Y.remelt.price.mass (y.player X).1 = _
    rw [← y.display.mass]
    exact (Y.metal.price.mass_iso (Graph.Rep.isoAt y.glimpse X)).trans (y.mass X)

end Good
end OAI.NumberTheory.Langlands.LatticeModifications.Mint
