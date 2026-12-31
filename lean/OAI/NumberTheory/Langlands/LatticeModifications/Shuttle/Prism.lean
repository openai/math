module

public import Mathlib.CategoryTheory.Functor.Currying
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Traverse
public import OAI.NumberTheory.Langlands.Probe.Broad

/-!
# Joint readings without currying
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open _root_.CategoryTheory DG


open Functor Probe AxisSum

/- Taking free linearization of a bifunctor. -/
namespace Headlights
variable {C D E : Type} [Category.{0} C] [Category.{0} D] [Category.{0} E]

variable (f : C ⥤ D ⥤ E)

open QFree

abbrev right (x : QFree C) := QFree.map (f.obj x.obj)
abbrev left (y : QFree D) := QFree.map (f.flip.obj y.obj)

lemma commutes (x z : QFree C) (a : x ⟶ z) (y w : QFree D) (b : y ⟶ w) :
    (right f x).map b ≫ (left f w).map a =
    (left f y).map a ≫ (right f z).map b := by
  refine QFree.naturality (right f x) (right f z) (fun y => (left f y).map a) ?_ y w b
  intro y w q
  refine (QFree.naturality (left f y) (left f w)
    (fun x => (right f x).map (gen q)) ?_ x z a).symm
  intro x z p
  simp only [left,right,QFree.map_gen]
  exact QFree.inclusion.map_comp _ _ |>.symm.trans
    ((congrArg QFree.inclusion.map ((f.map p).naturality q).symm).trans
      (QFree.inclusion.map_comp _ _))

@[instance_reducible] def duo : QFree C ⥤ QFree D ⥤ QFree E where
  obj := right f
  map a := ⟨fun y => (left f y).map a, fun y w b => commutes f _ _ a y w b⟩
  map_id x := NatTrans.ext (funext fun y => (left f y).map_id x)
  map_comp a b := NatTrans.ext (funext fun y => (left f y).map_comp a b)

end Headlights

variable {ι : Type} (d : ι → ℕ) (s t : Set (ι → ℚ))
variable (A : DGCat.{0})

abbrev pairedLine : SubLine d s ⥤ SubLine d t ⥤ Line ℚ (Sum.elim d d) :=
  SubLine.inc _ _ ⋙ Headlights.duo (CategoryTheory.Functor.curry.obj (AxisSum.join ℚ d d)) ⋙
    (whiskeringLeft ..).obj (SubLine.inc _ _)

/-- Reading the joint display. -/
abbrev prism : (Probe.cat ℚ (Sum.elim d d) A).Obj ⥤
    SubLine d s ⥤ SubLine d t ⥤ A.Obj :=
  (pairedLine d s t ⋙ act (panel ℚ _ A) _ ⋙ flipFunctor _ _ _).flip

-- For elaboration performance at definitional equalities through stacked diagrams.
set_option backward.isDefEq.lazyProjDelta false


lemma prism_eval (i : SubLine d s) :
    prism d s t A ⋙ (evaluation _ _).obj i =
      (SubLine.inc d t ⋙ (lineR d d i.level ⋙ panel ℚ _ A)).flip := rfl

lemma prism_act (j : SubLine d t) :
    prism d s t A ⋙ act ((evaluation _ _).obj j) _ =
      (SubLine.inc d s ⋙ (lineL d d j.level ⋙ panel ℚ _ A)).flip := rfl

variable {A d}

lemma ray_strict {B : DGCat.{0}} (F : Strict A B) :
    (F.post (Probe.shape ℚ d)).h ⋙ ray d s B = ray d s A ⋙ act F.h _ := by
  have e := ray_post d s F.enh
  rwa [Strict.enh_post, Strict.enh_h, Strict.enh_h] at e

private lemma bend (B : Type) [Category.{0} B] (G : B ⥤ (Probe.cat ℚ d A).Obj) :
    (SubLine.inc d s ⋙ (panel ℚ _ A ⋙ (whiskeringLeft ..).obj G)).flip =
      G ⋙ ray d s A := rfl

lemma prism_curry (c : AxisCurry ℚ d d A) (e : c.Broad) :
    c.cur.h ⋙ ray d s _ ⋙ act (ray d t _) _ = prism d s t A := by
  apply traverse
  · intro i
    rw [Functor.assoc,Functor.assoc (ray d s _), act_eval, ← Functor.assoc (ray d s _),ray_eval,
      prism_eval, ← e.right, bend, Functor.assoc]
  · intro j
    rw [Functor.assoc,Functor.assoc (ray d s _),act_comp,ray_eval,Probe.eval,← ray_strict,
      prism_act, ← e.left, bend, Functor.assoc]

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
