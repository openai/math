module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.LoopRide
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Dials

/-!
# Extensionality of triple readings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open _root_.CategoryTheory DG


open Functor

variable {I J C D : Type} [Category.{0} I] [Category.{0} J]
  [Category.{0} C] [Category.{0} D]

private lemma cross_ext {u v : I ⥤ J ⥤ C}
    (h : ∀ i, u.obj i = v.obj i) (k : ∀ j, u.flip.obj j = v.flip.obj j) : u = v := by
  refine KillSpec.Allows.panel_ext k (fun f i => ?_)
  change (u.obj i).map f ≍ (v.obj i).map f
  rw [h]

theorem traverse {u v : C ⥤ I ⥤ J ⥤ D}
    (h : ∀ i, u ⋙ (evaluation _ _).obj i = v ⋙ (evaluation _ _).obj i)
    (k : ∀ j, u ⋙ act ((evaluation _ _).obj j) _ = v ⋙ act ((evaluation _ _).obj j) _) :
    u = v := by
  have e : u.flip ⋙ flipFunctor _ _ _ = v.flip ⋙ flipFunctor _ _ _ :=
    cross_ext (fun i => congrArg Functor.flip (h i)) (fun j => congrArg Functor.flip (k j))
  exact congrArg (fun f => (f ⋙ flipFunctor _ _ _).flip) e

lemma act_comp {E : Type} [Category.{0} E] (f : C ⥤ D) (g : D ⥤ E) :
    act f I ⋙ act g I = act (f ⋙ g) I := rfl

lemma act_eval (f : C ⥤ D) (i : I) :
    act f I ⋙ (evaluation _ _).obj i = (evaluation _ _).obj i ⋙ f := rfl

lemma flip_eval (j : J) :
    flipFunctor I J C ⋙ (evaluation _ _).obj j = act ((evaluation _ _).obj j) _ := rfl

lemma flip_act (i : I) :
    flipFunctor I J C ⋙ act ((evaluation _ _).obj i) _ = (evaluation _ _).obj i := rfl


open Probe

variable {ι : Type} {d : ι → ℕ} {s : Set (ι → ℚ)}
variable {A B : DGCat.{0}}

-- For elaboration performance at definitional equalities through stacked diagrams.
set_option backward.isDefEq.lazyProjDelta false


lemma dial_eval (x : SubLine d s) :
    dial d s A ⋙ (evaluation _ _).obj x = (vert A x).h := rfl

lemma ray_eval (x : SubLine d s) :
    ray d s A ⋙ (evaluation _ _).obj x = Probe.eval ℚ d A x.level := rfl

lemma dial_strict (F : Strict A B) :
    (F.post (SubLine.shape d s)).h ⋙ dial d s B = dial d s A ⋙ act F.h _ := by
  have e := dial_post d s F.enh
  rwa [Strict.enh_post, Strict.enh_h, Strict.enh_h] at e

theorem loop_dial (G : (A ⇉ SubLine.cat d s B).Obj) (t : Set (ι → ℚ)) :
    loopRide G (Probe.shape ℚ d) ⋙ dial d s _ ⋙ act (ray d t B) _ =
      ray d t A ⋙ act (G.h ⋙ dial d s B) _ ⋙ flipFunctor _ _ _ := by
  apply traverse
  · intro i
    erw [Functor.assoc, Functor.assoc (dial d s _),act_eval,
      ← Functor.assoc (dial d s _), dial_eval, ← Functor.assoc, loop_vert, ray_post,
      DGCat.Obj.comp_h,Strict.enh_h]
    rw [Functor.assoc (ray d t _),Functor.assoc (act _ _),flip_eval,act_comp,
      Functor.assoc G.h,dial_eval]
  · intro j
    rw [Functor.assoc, Functor.assoc (dial d s _),act_comp,ray_eval,Probe.eval,← dial_strict,
      ← Functor.assoc,loop_point]
    rw [Functor.assoc (ray d t _),Functor.assoc (act _ _),flip_act,act_eval,
      ← Functor.assoc (ray d t _),ray_eval,Probe.eval,Functor.assoc]

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
