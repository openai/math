module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Card.Post
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Bounds
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Cut
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Read horizontal jets

To use the diagonal geometry (`Card`) for taking jets in the cut system
(`Stock`), we want to read the jet of a wire as a wire again. Use,
on a horizontal, the identification of plain sections at width m with
the tensor by the tape wire H. This file: the reading on wires this gives
us for sections of *reduction* (i.e., jets); how to enter a cut; and
that if we start on clear cuts it's particularly nice (jet is just
tensor by H).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Card

open CategoryTheory.Langlands

open scoped Ac ENNReal
open ArithmeticIntersections Arith Scope FundamentalCurve Prolongation
variable [Serre.Available.{0}] {C : Ac.{0}} [Tensor C]
  {S : Scope C} {R : Arith} {P : S.Paint R}
  {t : CohomTape C} {p : Nat.Primes} {m : ℝ} {X Y : C}
variable (K : Card P t p m)

abbrev dim : K.s.H := K.s.wire K.H

abbrev drop : AT (K.c.H0 m) (K.reduced m) := (red K.u).post (K.c.H0 m)

/-- Jets of a horizontal object. On such an object, plain sections
at width m identify via reduction with jets. -/
def mark (A) : IsoA (inc K.s.H (K.dim ⊗ₒ A)) (K.reduced m (K.s.i A)) :=
  (K.good.read K.pos A).trans (K.red_wire A).iso

theorem mark_hom (A) :
    (K.mark A).hom = (K.good.read K.pos A).hom ≫ₐ K.drop.app _ := rfl

theorem mark_nat {A B} (f : Mor A B) :
    (inc K.s.H).map (K.dim ◁ₐ f) ≫ₐ (K.mark B).hom =
    (K.mark A).hom ≫ₐ (K.reduced m).map (K.s.i.map f) := by
  erw [mark_hom, mark_hom, raₐ% K.good.read_natural K.pos f, K.drop.natural, Mor.seq_assoc]
  rfl

def unpack (A) : IsoA (K.up (K.H ⊗ₒ A)) (inc K.s.H (K.dim ⊗ₒ K.s.wire A)) :=
  (inc K.s.H).iso (K.s.wire.mul _ _).symm

def meet (A) : IsoA (K.up (K.H ⊗ₒ A)) (K.j m (wb P A)) :=
  (K.unpack A).trans <| (K.mark (K.s.wire A)).trans ((K.reduced m).iso (K.seatIso.app A))

theorem meet_hom (A) :
    (K.meet A).hom = (K.unpack A).hom ≫ₐ (K.mark (K.s.wire A)).hom ≫ₐ
      (K.reduced m).map (K.seatIso.app A).hom := rfl

theorem meet_nat (f : Mor X Y) :
    K.up.map (K.H ◁ₐ f) ≫ₐ (K.meet Y).hom =
      (K.meet X).hom ≫ₐ (K.j m).map ((wb P).map f) := by
  rw [meet_hom, meet_hom]
  change (inc K.s.H).map _ ≫ₐ (inc K.s.H).map (K.s.wire.mul _ _).inv ≫ₐ _ =
    _ ≫ₐ (K.reduced m).map _
  rw [← raₐ% AF.map_seq, STFun.mul_inv_nat, AF.map_aid, raₐ% AF.map_seq,
    raₐ% mark_nat, Mor.seq_assoc, Mor.seq_assoc,
    ← (K.reduced m).map_seq, ← (K.reduced m).map_seq]
  erw [K.seatIso.natural f]
  rfl

theorem meet_inv_nat (f : Mor X Y) :
    (K.j m).map ((wb P).map f) ≫ₐ (K.meet Y).inv =
      (K.meet X).inv ≫ₐ K.up.map (K.H ◁ₐ f) :=
  IsoA.inv_natural (K.meet_nat f)

def enter (a : Sb (K.j m (wb P X))) : S.Cut (K.H ⊗ₒ X) :=
  K.stamp ((K.meet X).inv.push a)

abbrev store : Stock P K.H where
  V := Prolongation K.s.H
  D := K.drum
  len := length K.s.H
  enter := K.enter

theorem entry_clear (a : S.Cut X) (ha : (P.bundle X).Clear (P.chip a)) :
    K.store.entry a = S.sys.ten.lcyl K.H a := by
  obtain ⟨b,rfl,h⟩ := K.clear a ha
  let i := ((P.bundle X).sat (P.chip (K.send b))).incl
  let f := K.s.i.map b.incl ≫ₐ (K.seatIso.app X).hom
  have e : f.range = (K.F.c.map i).range := by
    unfold f
    rw [Mor.range_seq, K.seatIso_hom, Mor.seq_push]
    change Mor.push _ (K.s.sub b) = _
    rw [h, BasedAddMap.sub, ← Mor.seq_push, IsoA.hom_inv, Mor.aid_push]
    rfl
  let w := (K.dim ◁ₐ b.incl) ≫ₐ (K.s.wire.mul K.H X).hom
  have eq : (K.mark _).hom ≫ₐ (K.reduced m).map f =
      (inc K.s.H).map w ≫ₐ (K.meet X).hom := by
    rw [AF.map_seq, ← raₐ% mark_nat, meet_hom]
    dsimp only [unpack, w, AF.iso_hom, IsoA.symm_hom]
    rw [← raₐ% AF.map_seq, Mor.seq_assoc _ (K.s.wire.mul _ _).hom, IsoA.hom_inv, Mor.seq_aid]
  have mono : f.Monic :=
    (K.seat.exact.map_monic b.incl_monic).seq (K.seatIso.app _).hom_monic
  change K.stamp ((K.meet _).inv.push ((K.reduced m).map (K.F.c.map i)).range) = _
  rw [← AF.sub_range_of_monic _ (K.F.exactC.map_monic (Sb.incl_monic _)), ← e,
    AF.sub_range_of_monic _ mono]
  have r := congrArg Mor.range eq
  rw [Mor.range_seq, (K.mark _).hom_epic.range, Mor.push_top, Mor.range_seq] at r
  rw [r, ← Mor.seq_push, IsoA.hom_inv, Mor.aid_push, K.signed_range,
    ← K.send.app_lcyl, K.s.wire.wireSys_lcyl, Mor.range_seq]
  rfl

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Card
