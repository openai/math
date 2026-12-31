module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Data
public import OAI.NumberTheory.Langlands.DG.PostWhisk

/-! # Applying enhanced inclines pointwise on diagrams -/


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse
open CategoryTheory Limits DG
attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj


variable {C D : DGCat.{0}} {K : Shape}

namespace Mark

variable (m : Mark C)

/-- Mark on diagrams. -/
@[instance_reducible]
def rows (K : Shape) : Mark (K ⤇ C) where
  T := m.T.post K
  s := Aligned.adjust (post2 K m.s) (DGCat.Obj.eta_post ..) rfl

theorem rows_s (K : Shape) :
    Aligned (m.rows K).s (post2 K m.s) :=
  Aligned.adj _ (DGCat.Obj.eta_post ..) rfl

theorem rows_arrow (F : Diag K C) :
    (m.rows K).arrow F = m.on F := by
  apply Aligned.eq
  exact ((m.rows_s _).vertex _).trans
    ((Aligned.of_eq (atV_post2 ..)).trans (m.on_aligned _).symm)

theorem value (X : Diag K C) (Y : Enh C D) :
    Aligned (preMap X (m.before Y)) (postMap Y (m.on X)) := by
  exact ((m.before_aligned Y).pre X).trans <|
    (preMap_postMap Y X m.s).trans ((m.on_aligned _).post Y).symm

theorem rows_before (Y : Enh C D) :
    Aligned (post2 K (m.before Y)) ((m.rows K).before (Y.post K)) := by
  exact ((m.before_aligned Y).post₂ _).trans <|
    (post2_postMap ..).trans
    (((m.rows_s _).post _).symm.trans ((m.rows K).before_aligned _).symm)

theorem columns {L : Shape} (X : Diag L (K ⤇ C)) (Y : Enh C D) :
    Aligned (preMap X (post2 K (m.before Y)))
      (postMap (Y.post K) ((m.rows K).on X)) :=
  ((m.rows_before _).pre X).trans ((m.rows K).value ..)

end Mark

namespace Gradient

variable (G : Gradient C)

/-- Incline action on diagrams. -/
@[instance_reducible]
def rows (K : Shape) : Incline (K ⤇ C) where
  act a := (G.act a).post K
  step _ _ h := (underlying _ _).map (post2 K (G.step h))
  refl a := by rw [G.refl, post2_id, CategoryTheory.Functor.map_id]; rfl
  trans _ _ _ x y := by rw [← Functor.map_comp, ← post2_comp, G.trans]
  zero := by
    let i := G.zero.some
    have : Nonempty ((G.act 0).post K ≅ (K ⤇ C).eta) :=
      ⟨asIso (post2 K i.hom) ≪≫ eqToIso (DGCat.Obj.eta_post ..)⟩
    exact ⟨(underlying _ _).mapIso this.some ≪≫ eqToIso (DGCat.eta_h ..)⟩

theorem rows_step_apply {a b} (h : a ≤ b) (X : Diag K C) :
    ((G.rows K).step h).app X = preMap X (G.step h) :=
  atV_post2 ..

-- Speed up defeq through large diagram types.
set_option backward.isDefEq.lazyProjDelta false in
theorem rows_after (K : Shape) {m d} (h : G.After m d) :
    (G.rows K).After (m.rows K) d := by
  obtain ⟨d0,w,ws,wn⟩ := h
  let W a := ((m.T.comp (G.act a)).post K).h
  let A a := ((G.rows K).act a).h ⋙ (m.rows K).h
  have e (a) : A a = W a := by
    unfold W
    rw [DGCat.Obj.comp_post,DGCat.Obj.comp_h]
    rfl
  let B a : A a ≅ ((G.rows K).act (a+d)).h :=
    eqToIso (e a) ≪≫ (underlying _ _).mapIso (asIso (post2 K (w a).hom))
  have abe a X : Aligned ((B a).hom.app X) (preMap X (w a).hom) := by
    have k : Aligned ((B a).hom.app X) (atV (post2 K (w a).hom) X) := by
      let r : ∀ {U} (q : U = W a),
          Aligned (((eqToIso q) ≪≫ (underlying _ _).mapIso
            (asIso (post2 K (w a).hom))).hom.app X) (atV (post2 K (w a).hom) X) := by
        rintro _ rfl
        exact .of_eq (Category.id_comp _)
      exact r (e a)
    exact k.trans (.of_eq (atV_post2 ..))
  refine ⟨d0,B,fun a X => ?_,fun a b s X => ?_⟩
  · rw [rows_step_apply,← ws a,preMap_comp,m.rows_arrow]
    apply Aligned.eq
    exact ((m.on_aligned _).trans <| (preMap_preMap X (G.act a) m.s).trans
      ((m.on_aligned _).pre _).symm).comp (abe a X)
  · rw [rows_step_apply,rows_step_apply]
    apply Aligned.eq
    refine (((postMap_aligned m.T _).symm.trans
      (preMap_postMap ..).symm).comp (abe _ _)).trans ?_
    rw [← preMap_comp,wn,preMap_comp]
    exact (abe a X).symm.comp .refl

end Gradient

end OAI.NumberTheory.Langlands.LatticeModifications.Collapse
