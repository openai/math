module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Slate

/-!
# Exposure formulas

We factor `Slate.fuse` through a passive band when the joint sheet
is bounded. The wire arrows are calculated through tray batteries:
no compatibility assumptions on a chooser of slates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}


private lemma total {C : I → Ac.{0}} [∀ i, Abel (C i)] (P : ULPlan U C)
    [Serre.Available.{0}] {X Y} (a : P.ok X) (b : P.ok Y) (d) :
    (P.totalIso X a).inv ≫ₐ P.totalMap X Y d =
      P.map (P.obj X a) (P.obj Y b) d ≫ₐ (P.totalIso Y b).inv := by
  apply (P.totalIso Y b).hom_monic.cancel.mp
  rw [Mor.seq_assoc, Mor.seq_assoc, P.totalMap_hom _ _ a b, ← Mor.seq_assoc]
  simp

open Bench.Thread
variable [Serre.Available.{0}]

abbrev Starlight.Strand (f : Starlight) (U : UFrame I) :=
  Bench.thread U (fun _ => f.B)

namespace Starlight
variable (f U)

abbrev voice (x : Strand f U) := f.see U (f.via U x)
abbrev hum {x y : Strand f U} (d : Bench.Thread.Arr x y) : Mor (f.voice U x) (f.voice U y) :=
  (f.setting U).arr d

abbrev beam := Bench.fiber U (fun _ => f.B)

variable {x y : Strand f U}

def spool (d : ∀ i, Mor (x.1 i) (y.1 i)) : Mor x y :=
  ⟨d⟩

lemma hum_pas (d : Mor x y) :
    (f.see U).map ((f.via U).map d) = f.hum U (wire d) := by
  exact Stock.Step.functor_map U _ (fun _ => f.scale) (f.via U x) (f.via U y)
    (fun i => f.tight.bind.t.map ((f.beam U i).map d))

lemma via_same {a b : Mor x y} (h : ∀ᶠ i in U.f, (f.beam U i).map a = (f.beam U i).map b) :
    (f.via U).map a = (f.via U).map b :=
  (U.ranked (fun _ => f.H)).map_congr_ae _ _
    (h.mono fun _ hi => congrArg f.tight.bind.t.map hi)

lemma via_iso (a : Mor x y) (h : ∀ᶠ i in U.f, ((f.beam U i).map a).IsIso) :
    ((f.via U).map a).IsIso :=
  (U.ranked (fun _ => f.H)).map_isIso _ _ (h.mono fun _ hi => f.tight.bind.t.map_isIso hi)

end Starlight

namespace Slate
variable (s t : Slate f U m)

/-- Solo compatibility for tapes. -/
lemma solo_meal (g : Tape (f.press m) s.box t.box) :
    s.solo.hom ≫ₐ mealMap U (f.lamp m) g =
      f.hum U (x := s.tray) (y := t.tray) (fun i => (f.press m).fire i (g.val i)) ≫ₐ t.solo.hom := by
  exact total (f.setting U).plan s.room t.room (g.map (f.lamp m))

/-- Joint tray is safe to develop. -/
abbrev Poses : Prop :=
  ∃ c, ∀ᶠ i in U.f, f.B.rank ((f.press m).value (s.box.mul t.box) i) ≤ c

abbrev joined (p : s.Poses t) : Slate f U m := ⟨_,p⟩

namespace Poses
variable {s t} (p : s.Poses t)

abbrev slate := s.joined t p

def weave : Mor (s.tray ⊗ₒ t.tray) p.slate.tray :=
  f.spool U fun i => (f.press m).mult i (s.box i) (t.box i)

def band : Mor (s.full ⊗ₒ t.full) p.slate.full :=
  ((f.via U).mul _ _).hom ≫ₐ (f.via U).map p.weave

lemma fuse : s.fuse t = (f.see U).map p.band ≫ₐ p.slate.solo.hom := by
  unfold Slate.fuse band
  rw [AF.map_seq, f.hum_pas U, Mor.seq_assoc]
  congr 1
  exact total (f.setting U).plan ((f.setting U).ok (s.tray ⊗ₒ t.tray))
    p.slate.room (fun i => (f.lamp m i).eval.map ((f.press m).mult i (s.box i) (t.box i)))

end Poses

abbrev Splits :=
  ∀ᶠ i in U.f, ((f.press m).mult i (s.box i) (t.box i)).IsIso

namespace Splits
variable {s t} (b : s.Splits t)
include b

omit [Serre.Available] in
lemma poses : s.Poses t := by
  obtain ⟨c, hc⟩ := (s.tray ⊗ₒ t.tray).2
  refine ⟨c, ?_⟩
  filter_upwards [hc, b] with i hi e
  exact (f.B.rank_eq (f.B.F.iso e.iso)).ge.trans hi

lemma band : b.poses.band.IsIso :=
  ((f.via U).mul _ _).hom_isIso.seq (f.via_iso U _ b)

lemma fuse : (s.fuse t).IsIso := by
  rw [b.poses.fuse]
  exact ((f.see U).map_isIso b.band).seq b.poses.slate.solo.hom_isIso

end Splits

end Slate

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
