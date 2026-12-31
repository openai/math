module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.CarryLaw.Carry
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.High
public import OAI.NumberTheory.Langlands.RichNoNeg

/-!
# Transport of packet relief
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Test
open _root_.CategoryTheory DG Collapse


set_option backward.isDefEq.lazyProjDelta false

private inductive Related {C : Type} [Category.{0} C] {x y : C} (f : x ⟶ y) :
    ∀ {z w : C}, (z ⟶ w) → Prop
  | mk {w} {g : x ⟶ w} (i : y ≅ w) (h : f ≫ i.hom = g) : Related f g

section
variable {C : Type} [Category.{0} C] {x y z w u v : C}
    {f : x ⟶ y} {g : z ⟶ w} {e : u ⟶ v}

private lemma Related.aligned (h : Aligned f g) : Related f g := by
  cases h
  exact .mk (Iso.refl _) (Category.comp_id _)

private lemma Related.trans (h : Related f g) (k : Related g e) : Related f e := by
  cases h with | mk i hi =>
  cases k with | mk j hj =>
  exact .mk (i ≪≫ j) (by rw [Iso.trans_hom, ← Category.assoc, hi, hj])

private lemma Related.elim' {g : x ⟶ w} (h : Related f g) :
    ∃ i : y ≅ w, f ≫ i.hom = g := by
  cases h with | mk i hi => exact ⟨i,hi⟩

private lemma Related.map {D : Type} [Category.{0} D] (h : Related f g) (F : C ⥤ D) :
    Related (F.map f) (F.map g) := by
  cases h with | mk i hi =>
  exact .mk (F.mapIso i) (by rw [Functor.mapIso_hom, ← Functor.map_comp, hi])

end


private lemma Related.post {K : Shape} {C D : DGCat.{0}} (F : Enh C D)
    {x y z w : Diag K C} {f : x ⟶ y} {g : z ⟶ w} (h : Related f g) :
    Related (postMap F f) (postMap F g) :=
  (.trans (.aligned (postMap_aligned _ _))
    (.trans (h.map _) (.aligned (postMap_aligned _ _).symm)))

variable [PushLaw] {ι κ : Type} {S : Test ι} {T : Test κ}
    (m : S.Push) (n : T.Push) {C D : DGCat.{0}}

private lemma arrowAlign (X : (S.Rep C).Obj) :
    Aligned ((m.mark C).arrow X) (postMap X m.core.s) := by
  rw [m.arrow_mark]
  exact ((Aligned.eqToHom _).comp .refl).trans (.of_eq (Category.id_comp _))

private lemma carryPost (F : Enh C D) :
    (m.mark C).Backs (m.mark D) (F.post S.T.bar).h := by
  intro X
  apply Related.elim'
  apply Related.aligned
  refine (postMap_aligned _ _).symm.trans ?_
  refine ((arrowAlign m _).post _).trans ?_
  refine (postMap_postMap ..).symm.trans ?_
  change Aligned _ ((m.mark D).arrow ((F.post _).ob X))
  rw [F.post_ob]
  exact (arrowAlign m _).symm

private lemma carryPre (F : Enh S.T T.T)
    (r : Related (preMap F n.core.s) (postMap F m.core.s)) :
    (n.mark C).Backs (m.mark C) (F.pre C).h := by
  intro X
  apply Related.elim'
  refine .trans (.aligned (preMap_aligned _ _).symm) ?_
  refine .trans (.aligned ((arrowAlign n _).pre _)) ?_
  refine .trans (.aligned (preMap_postMap ..)) ?_
  refine .trans (r.post _) ?_
  refine .trans (.aligned (postMap_postMap ..).symm) ?_
  exact .aligned (arrowAlign m _).symm

section
open Functor
omit [PushLaw] in
@[instance_reducible]
private def hComp {C D E : DGCat.{0}} (G : Enh D E) (F : Enh C D) :
    (G.comp F).h ≅ F.h ⋙ G.h :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intros
    simp [DGCat.Obj.comp_h_map])

variable (F : Enh S.T T.T) (A : S.Packet ⥤ T.Packet)
    (i : S.gen ⋙ F.h ≅ A ⋙ T.gen)
include i

private lemma left :
    ∃ l : S.gen ⋙ (n.core.T.comp F).h ≅ A ⋙ n.move.f ⋙ T.gen, ∀ x,
      n.core.arrow (F.ob (S.gen.obj x)) ≫ l.hom.app x =
        i.hom.app x ≫ T.gen.map (n.s.app (A.obj x)) := by
  obtain ⟨k,e⟩ := n.core_on
  refine ⟨isoWhiskerLeft _ (hComp _ _) ≪≫ (associator ..).symm ≪≫
    isoWhiskerRight i _ ≪≫ associator .. ≪≫ isoWhiskerLeft _ k, fun x => ?_⟩
  change _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ n.core.h.map (i.hom.app x) ≫ 𝟙 _ ≫
    k.hom.app (A.obj x) = _
  simp only [Category.id_comp]
  erw [← n.core.naturality_assoc, ← e]
  rfl

private lemma right (j : m.move.f ⋙ A ≅ A ⋙ n.move.f)
    (h : ∀ x, A.map (m.s.app x) ≫ j.hom.app x = n.s.app (A.obj x)) :
    ∃ r : S.gen ⋙ (F.comp m.core.T).h ≅ A ⋙ n.move.f ⋙ T.gen, ∀ x,
      F.h.map (m.core.arrow (S.gen.obj x)) ≫ r.hom.app x =
        i.hom.app x ≫ T.gen.map (n.s.app (A.obj x)) := by
  obtain ⟨k,e⟩ := m.core_on
  refine ⟨isoWhiskerLeft _ (hComp _ _) ≪≫ (associator ..).symm ≪≫
    isoWhiskerRight k _ ≪≫ associator .. ≪≫ isoWhiskerLeft _ i ≪≫
    (associator ..).symm ≪≫ isoWhiskerRight j _ ≪≫ associator .., fun x => ?_⟩
  change _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ F.h.map (k.hom.app x) ≫ 𝟙 _ ≫
    i.hom.app _ ≫ 𝟙 _ ≫ T.gen.map (j.hom.app x) ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]
  erw [← Category.assoc, ← Functor.map_comp, e, ← h, Functor.map_comp]
  exact i.hom.naturality_assoc (m.s.app x) _

private lemma commute [RoofLaw] {d} (u : T.Rich d)
    (j : m.move.f ⋙ A ≅ A ⋙ n.move.f)
    (h : ∀ x, A.map (m.s.app x) ≫ j.hom.app x = n.s.app (A.obj x)) :
    Related (preMap F n.core.s) (postMap F m.core.s) := by
  obtain ⟨l,a⟩ := left n F A i
  obtain ⟨r,b⟩ := right m n F A i j h

  have cp := (S.presented_null T.T).toControl
  obtain ⟨k,c⟩ := cp.lift_iso (F:=n.core.T.comp F) (G:=F.comp m.core.T) (fun x y =>
    (u.noNeg _ _).of_iso (l.symm.app x) (r.symm.app y)) (l ≪≫ r.symm)
  let L := eqToHom (F.eta_comp).symm ≫ preMap F n.core.s
  let R := eqToHom (F.comp_eta).symm ≫ postMap F m.core.s
  have la : Aligned L (preMap F n.core.s) :=
    ((Aligned.eqToHom _).comp .refl).trans (.of_eq (Category.id_comp _))
  have ra : Aligned R (postMap F m.core.s) :=
    ((Aligned.eqToHom _).comp .refl).trans (.of_eq (Category.id_comp _))
  refine .trans (.aligned la.symm) (.trans (.mk k ?_) (.aligned ra))
  refine cp.ext (F:=F) (G:=F.comp m.core.T) (fun x y =>
    (u.noNeg _ _).of_iso (i.symm.app x) (r.symm.app y)) ?_
  intro x
  rw [atV_comp,c,(la.vertex _).eq,(ra.vertex _).eq,atV_preMap,atV_postMap]
  change n.core.arrow _ ≫ l.hom.app x ≫ r.inv.app x = _
  erw [← Category.assoc, a, ← b, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  rfl
end

theorem carry [RoofLaw] : CarryLaw where
  pre m n _u _r F A _ h k C := by
    obtain ⟨j,w⟩ := k
    exact carryPre m n F (commute m n F A h.some _r j w)
  post m _ _ F := carryPost m F

end OAI.NumberTheory.Langlands.LatticeModifications.Test
