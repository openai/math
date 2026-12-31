module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Slope
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Exposure
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Climb
import OAI.NumberTheory.Langlands.LatticeModifications.RevMult

/-!
# The duplication primitive under campaign enlargement
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}


open Cuisine.Tide

namespace Slate

structure Copies (s : Slate f U m) (n : f.records I) : Prop where
  collars : Collars (f.years I) U m n
  homes : Homes (f.years I) U m s.box

namespace Copies
variable {s t : Slate f U m} {n : f.records I}
variable (a : s.Copies n)
include a

lemma agree : ∀ᶠ i in U.f,
    (f.press m).value s.box i = (f.press n).value s.box i := by
  filter_upwards [a.collars, a.homes] with i c h
  exact Machine.same_wire (M := f.press m) (R := (f.press n).R) c h

lemma climbs : Tide.climbs (f.years I) m n U s.box :=
  a.collars.climbs a.homes

abbrev copy : Slate f U n := ⟨s.box, by
  obtain ⟨c,h⟩ := s.trim
  refine ⟨c, ?_⟩
  filter_upwards [h,a.agree] with i hi e
  rw [← e]
  exact hi⟩

lemma joint (b : t.Copies n) (p : s.Poses t) : p.slate.Copies n where
  collars := a.collars
  homes := (a.homes.and b.homes).mono fun _ h => h.1.mul h.2

def gait : Mor s.tray a.copy.tray :=
  f.spool U fun _ => ULPlan.jump _ _

variable [Serre.Available.{0}]

def hop : IsoA s.full a.copy.full :=
  (f.via_iso U a.gait (by
    filter_upwards [a.agree] with i e
    change (ULPlan.jump _ _).IsIso
    change (f.beam U i) s.tray = (f.beam U i) a.copy.tray at e
    simpa only [ULPlan.jump, dite_eq_left e] using (IsoA.ofEq e).hom_isIso)).iso

omit a [Serre.Available] in
private lemma map_jump {A B : Ac.{0}} (F : AF A B) {x y : A} (e : x = y) :
    F.map (ULPlan.jump x y) = ULPlan.jump _ _ := by
  cases e; simp

private lemma hom : a.hop.hom = (f.via U).map a.gait := rfl

lemma solo :
    (f.see U).map a.hop.hom ≫ₐ a.copy.solo.hom = s.solo.hom ≫ₐ (climb a.climbs).hom := by
  apply a.copy.solo.inv_monic.cancel.mp
  have h :
      (climb a.climbs).hom ≫ₐ a.copy.solo.inv =
      s.solo.inv ≫ₐ (f.setting U).plan.map _ _ (fun _ => ULPlan.jump _ _) :=
    (f.setting U).plan.totalMap_hom _ _ s.room a.copy.room _
  rw [Mor.seq_assoc, a.copy.solo.hom_inv, Mor.seq_aid, Mor.seq_assoc, h,
    ← Mor.seq_assoc, s.solo.hom_inv, Mor.aid_seq]
  change (f.see U).map ((f.via U).map a.gait) = _
  rw [f.hum_pas U]
  apply (f.setting U).plan.map_congr_ae
  filter_upwards [a.agree] with i e
  exact map_jump (f.lamp m i).eval e

omit a [Serre.Available] in
private lemma mult_jump {A : Ac} [Tensor A] {X Y Z X' Y' Z' : A}
    (x : X = X') (y : Y = Y')
    {d : Mor (X ⊗ₒ Y) Z} {d' : Mor (X' ⊗ₒ Y') Z'}
    (e : ArrowEq d d') :
    ULPlan.jump X X' ⊗ₐ ULPlan.jump Y Y' ≫ₐ d' = d ≫ₐ ULPlan.jump Z Z' := by
  cases x; cases y; cases e; simp

variable (b : t.Copies n) (p : s.Poses t)

omit [Serre.Available] in
lemma poses (p : s.Poses t) : a.copy.Poses b.copy :=
  (a.joint b p).copy.trim

lemma band : a.hop.hom ⊗ₐ b.hop.hom ≫ₐ (a.poses b p).band =
    p.band ≫ₐ (a.joint b p).hop.hom := by
  unfold Poses.band
  rw [hom, hom, hom, ← Mor.seq_assoc, (f.via U).mul_nat,
    Mor.seq_assoc, Mor.seq_assoc, ← AF.map_seq, ← AF.map_seq]
  congr 1
  apply f.via_same
  filter_upwards [a.agree,b.agree,a.collars,a.homes,b.homes] with i x y c g h
  exact mult_jump x y (Machine.same_mult (M := f.press m) (R := (f.press n).R) c g h)

lemma fuse :
    (f.see U).map (a.hop.hom ⊗ₐ b.hop.hom) ≫ₐ a.copy.fuse b.copy =
      s.fuse t ≫ₐ (climb (a.joint b p).climbs).hom := by
  rw [(a.poses b p).fuse, p.fuse, ← Mor.seq_assoc, ← AF.map_seq,
    a.band b p, AF.map_seq, Mor.seq_assoc, Mor.seq_assoc]
  exact congrArg (((f.see U).map p.band) ≫ₐ ·) (a.joint b p).solo

abbrev delta : s.Change a.copy := (f.see U).iso a.hop

lemma meal_delta :
    s.mealIso a.copy a.delta = climb a.climbs := by
  apply IsoA.ext
  change s.solo.inv ≫ₐ (f.see U).map a.hop.hom ≫ₐ a.copy.solo.hom = _
  rw [a.solo, ← Mor.seq_assoc, s.solo.inv_hom, Mor.aid_seq]

lemma upTo {t' : Slate f U n} {F firm w} (α : s.Change t') :
    UpTo F firm w s t' α ↔ Skates F firm w a.copy t' (a.delta.symm.trans α) := by
  unfold UpTo Skates
  rw [a.copy.meal_trans s, meal_symm, a.meal_delta]
  exact ⟨fun h => h a.climbs, fun h _ => h⟩

end Copies
end Slate

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
