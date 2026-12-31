module
public import OAI.NumberTheory.Langlands.Probe.Show
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Gear.Calculus.GelCalculus

/-!
# The comparison on a panel, evaluated at a line

After replacing the diagram map DMap by postcomposition of enhancements,
the comparison with evaluation reduces to the strict law in DG.Post.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Gear.Calculus

open DG _root_.CategoryTheory Probe
open Functor

variable {σ : Type} {d : σ → ℕ} {C D : DGCat.{0}}

noncomputable abbrev eye (C : DGCat.{0}) (t : Line ℚ d) :=
  ofStrict (vert C ((spec ℚ d).corner t))

theorem extendTarget {x y z : Gear C D} {i} (p : x.Gel y i)
    (e : y.enh = z.enh) {j : x.h ≅ z.h} (k : ∀ X, Aligned (i.hom.app X) (j.hom.app X)) :
    x.Gel z j := by
  have t : y.h = z.h := by rw [← y.agrees, ← z.agrees, e]
  have : y = z := by cases y; cases z; cases e; cases t; rfl
  subst z
  have : i = j := Iso.ext (NatTrans.ext (funext fun X => (k X).eq))
  rwa [← this]

theorem slack {A B : Type*} [Category A] [Category B] {F G : A ⥤ B} (e : F = G)
    (X) {Y} (u : Y ⟶ F.obj X) :
    Aligned u (u ≫ (eqToHom e).app X) := by
  subst G
  exact .of_eq (Category.comp_id u).symm

private theorem along {α : Type*} {β : α → Sort*} {x y : α} (e : x = y)
    {v : β y} {P : ∀ a, β a → Prop} (p : P y v) :
    P x ((congrArg β e).mpr v) := by
  subst x
  exact p

-- For defeq comparisons with privates visible, pass both isos in one piece.
private def Tracks {A B : Type*} [Category A] [Category B] {F G H : A ⥤ B}
    (i : F ≅ G) (j : F ≅ H) : Prop :=
  ∀ X, Aligned (i.hom.app X) (j.hom.app X)

private theorem track {x y z : Gear C D} {i} (p : x.Gel y i)
    (e : y.enh = z.enh) {j : x.h ≅ z.h} (k : Tracks i j) :
    x.Gel z j := extendTarget p e k

-- Defeq through evaluation functors
set_option backward.isDefEq.lazyProjDelta false in
private theorem trackPanel {A B C D : Type*} [Category A] [Category B] [Category C] [Category D]
    {F G : A ⥤ D} {H : A ⥤ B ⥤ C} (i : F ≅ G)
    (V : D ⥤ B ⥤ C) (b) (e : ∀ X, (G ⋙ V).obj X = H.obj X)
    {j : G ⋙ V ≅ H} (k : ∀ X, j.hom.app X = eqToHom (e X)) :
    Tracks (isoWhiskerRight i (V ⋙ (evaluation ..).obj b))
      (isoWhiskerRight (isoWhiskerRight i V ≪≫ j)
        ((evaluation ..).obj b)) := by
  intro X
  let u := (V.map (i.hom.app X)).app b
  change Aligned u (u ≫ (j.hom.app X).app b)
  rw [k]
  exact slack (e X) b u

-- Defeq through evaluation functors
set_option backward.isDefEq.lazyProjDelta false in
theorem panelPost (F : C ⟶ D) (t : Line ℚ d) :
    ((ofMap (F.diag (shape ℚ d))).seq (eye D t)).Gel ((eye C t).seq (ofMap F))
      (isoWhiskerRight (postPanel d F) ((evaluation ..).obj t)) := by
  -- First undo postPanel's transport along the formula for F.diag.
  let H := F.rep.post (shape ℚ d)
  have e : F.diag (shape ℚ d) = DMap.mk H := by rw [← DMap.diag_mk, DMap.mk_rep]
  unfold postPanel
  refine along e (P := fun f
      (i : f.h ⋙ (panel ℚ d D).flip ≅
        (panel ℚ d C).flip ⋙ (whiskeringRight ..).obj F.h) =>
      ((ofMap f).seq (eye D t)).Gel ((eye C t).seq (ofMap F))
        (isoWhiskerRight i ((evaluation ..).obj t))) ?_
  have m : (ofMap (DMap.mk H)).Gel ⟨H,H.h,rfl⟩ (DMap.hMk H) :=
    ⟨DMap.mkRepIso H, (Iso.refl_trans _).trans (Iso.trans_refl _)⟩
  refine track (post m (eye D t)) ?_ ?_
  · let v := vert D ((spec ℚ d).corner t)
    exact (v.enh_comp H).trans (F.rep.vert_post _)
  · exact trackPanel (DMap.hMk H) (panel ℚ d D).flip t
      (H := (panel ℚ d C).flip ⋙ (whiskeringRight ..).obj F.h)
      (fun X => lines_comp F.rep X) (fun X => rfl)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Gear.Calculus
