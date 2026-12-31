module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Data
public import OAI.NumberTheory.Langlands.DG.Pre
public import OAI.NumberTheory.Langlands.DG.PostWhisk

/-!
# Precomposing inclines
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse
open CategoryTheory Limits DG
attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

variable {C : DGCat.{0}} (D : DGCat.{0})

theorem idLeft : (C.eta.pre D).enh = (C ⇉ D).eta := by
  rw [DGCat.Obj.eta_pre,Strict.id_enh]

namespace Mark

variable (m : Mark C)

def left : Mark (C ⇉ D) where
  T := (m.T.pre D).enh
  s := Aligned.adjust (pre2 D m.s) (idLeft D) rfl

lemma left_aligned : Aligned (m.left D).s (pre2 D m.s) :=
  Aligned.adj _ (idLeft D) rfl

variable {D}

lemma left_full (F : Enh C D) :
    Aligned ((m.left D).arrow F) (postMap F m.s) :=
  ((m.left_aligned D).vertex F).trans (Aligned.of_eq (atV_pre2 ..))

/-- After identifying strict precomposition on objects. -/
lemma left_arrow (F : Enh C D) : (m.left D).arrow F = m.before F := by
  apply Aligned.eq
  exact (m.left_full F).trans (m.before_aligned _).symm

end Mark

namespace Gradient

variable (G : Gradient C)

-- Several nested precomposition categories; helps defeq on enhancement types.
set_option backward.isDefEq.lazyProjDelta false

def left : Incline (C ⇉ D) where
  act a := ((G.act a).pre D).enh
  step _ _ h := (underlying _ _).map (pre2 D (G.step h))
  refl a := by rw [G.refl,pre2_id,CategoryTheory.Functor.map_id]; rfl
  trans _ _ _ x y := by rw [← Functor.map_comp,← pre2_comp,G.trans]
  zero := by
    let i := G.zero.some
    let j := asIso (pre2 D i.hom) ≪≫ eqToIso (idLeft D)
    exact ⟨(underlying _ _).mapIso j ≪≫ eqToIso (DGCat.eta_h ..)⟩

lemma left_apply {a b} (h : a ≤ b) (F : Enh C D) :
    ((G.left D).step h).app F = postMap F (G.step h) :=
  atV_pre2 ..

private lemma alignedLift {C D : DGCat.{0}} {x y : Enh C D} (f : x ⟶ y) [IsIso f]
    {u} (e : u = x.h) :
    ∃ j : u ≅ y.h, ∀ X, Aligned (j.hom.app X) (atV f X) := by
  subst u
  exact ⟨(underlying _ _).mapIso (asIso f),fun _ => Aligned.refl⟩

theorem left_after {m d} (h : G.Before m d) :
    (G.left D).After (m.left D) d := by
  obtain ⟨d0,w,ws,wn⟩ := h
  let W a := (((G.act a).comp m.T).pre D).enh.h
  let A a := ((G.left D).act a).h ⋙ (m.left D).h
  have e (a) : A a = W a := by
    unfold W
    rw [DGCat.Obj.comp_pre,Strict.comp_enh,DGCat.Obj.comp_h]
    rfl
  choose B hB using fun a => alignedLift (pre2 D (w a).hom) (e a)
  have bee a F : Aligned ((B a).hom.app F) (postMap F (w a).hom) :=
    (hB ..).trans (.of_eq (atV_pre2 ..))
  refine ⟨d0,B,fun a F => ?_,fun a b s F => ?_⟩
  · rw [left_apply,← ws a,postMap_comp]
    apply Aligned.eq
    exact ((m.left_full (F.comp _)).trans <| (postMap_postMap F (G.act a) m.s).trans
      ((m.before_aligned _).post _).symm).comp (bee a F)
  · rw [left_apply,left_apply]
    apply Aligned.eq
    refine (((Aligned.of_eq (Strict.enh_h_map (m.T.pre D) _)).trans
      ((preMap_aligned ..).symm.trans (preMap_postMap F m.T _))).comp (bee b F)).trans ?_
    rw [← postMap_comp,wn,postMap_comp]
    exact (bee a F).symm.comp .refl

end Gradient
end OAI.NumberTheory.Langlands.LatticeModifications.Collapse
