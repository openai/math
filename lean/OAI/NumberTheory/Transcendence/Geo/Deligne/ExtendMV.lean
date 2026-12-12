module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.Extend
public import OAI.NumberTheory.Transcendence.Geo.Deligne.MV
public import OAI.NumberTheory.Transcendence.Geo.Topos.GodExcision

/-!
# Excision and stalk lemmas for extension
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deligne

variable {K : Type} [Field K]
  {X Y Z W : SchFT K} {a : W ⟶ Z} {b : W ⟶ Y} {i : Z ⟶ X} {f : Y ⟶ X}


lemma excises_val (e : IsMVExcision i.hom f.hom)
    (h : IsPullback a.hom b.hom i.hom f.hom) (p : ValPt K) :
    Excises a.pt b.pt (i.pt : Z.pt p.s → _) f.pt where
  comm w := Subtype.ext (h.pt_comm w.val)
  mono := by
    have := e.mono
    exact fun _ _ q => Subtype.ext (i.hom.pt_injective (congrArg Subtype.val q))
  mono' := by
    have := e.mono
    have := h.mono_snd_of_mono
    exact fun _ _ q => Subtype.ext (b.hom.pt_injective (congrArg Subtype.val q))
  pull z y q := by
    have q' := congrArg Subtype.val q
    exact ⟨⟨h.ptLift z.val y.val q', by erw [← a.pt_over,h.ptLift_fst,z.property]⟩,
      Subtype.ext (h.ptLift_fst _ _ q'), Subtype.ext (h.ptLift_snd _ _ q')⟩
  lifts x := SFT.existsUnique_pt_of_val e x

lemma mv_sections (A : CxSh (valSite K)) : MV (sectionsF A.god) where
  empty {X} he := by
    intro n
    have : Subsingleton (((sectionsF A.god).obj (op X)).E n) :=
      ⟨fun _ _ => atPt_ext fun _ x => isEmptyElim x.val.support⟩
    infer_instance
  square e h := A.cart_excision _ _ _ _ (excises_val e h)

variable (P : (SNC K)ᵒᵖ ⥤ Cx)

lemma mv_extend : MV (extend P) :=
  mv_sections _

lemma val_affine (p : ValPt K) (x : X.pt p.s) :
    ∃ (Y : SchFT K) (f : Y ⟶ X) (y : Y.pt p.s), IsAffine Y.X ∧ Smooth Y.π ∧ f.pt y = x := by
  obtain ⟨U,z,g,rfl⟩ := p.refines.exists_lift X x
  obtain ⟨t,y,h⟩ := Scheme.OpenCover.exists_pt U.U.X.affineCover z.val
  let i := U.U.X.affineCover.f t
  have : IsLocallyNoetherian U.U.X := LocallyOfFiniteType.isLocallyNoetherian U.U.π
  have : IsSFT i := .mk
  let Y : SchFT K := ⟨_, i ≫ U.U.π⟩
  let j : Y ⟶ U.U := ⟨i,rfl⟩
  refine ⟨Y,j ≫ g,⟨y, by rw [← j.pt_over,show j.hom = U.U.X.affineCover.f t from rfl,h,z.property]⟩,
    ?_,inferInstanceAs (Smooth (i ≫ U.U.π)),(SFT.pt_comp _ _ _).trans
      (congrArg g.pt (Subtype.ext h))⟩
  dsimp [Y]
  infer_instance

lemma extend_ext_affine {n : ℤ} {s t : ((extend P).obj (op X)).E n}
    (h : ∀ (Y : SchFT K) [IsAffine Y.X] [Smooth Y.π] (f : Y ⟶ X),
      ((extend P).map f.op).f n s = ((extend P).map f.op).f n t) : s = t := by
  refine atPt_ext fun p x => ?_
  obtain ⟨Y,f,y,_,_,rfl⟩ := val_affine p x
  erw [← atPt_map, ← atPt_map]
  exact congrArg _ (h Y f)

attribute [local implicit_reducible] SnPair.openF

def stalkEval (A : CxSh (valSite K)) (p : ValPt K) :
    (associated (restrictBasis (sectionsF A))).stalk p ⟶ₖ A.stalk p :=
  (valSite K).germCxLift _ (fun _ z => atPt A p z) (fun _ _ _ _ _ _ => rfl)

lemma stalkEval_germ (A : CxSh (valSite K)) (p : ValPt K) (U : SNC K) (x n s) :
    (stalkEval A p).f n ((germAt (restrictBasis (sectionsF A)) U p x).f n s) =
      (atPt A p x).f n s := rfl

lemma stalkEval_bijective (A : CxSh (valSite K)) (p : ValPt K) (n) :
    Function.Bijective ((stalkEval A p).f n) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro s
    obtain ⟨U,x,s,rfl⟩ := germAt_surj _ _ s
    rw [stalkEval_germ]
    have good : (valSheets U.U).Good (U := U) (fun _ z => z) :=
      (valSheets_good (𝟙 U.U)).congr fun _ _ => SFT.pt_id _
    intro e
    obtain ⟨V,y,f,rfl,h⟩ := (A.sheets n).local_eq
      (A.map_sectionEval (U := valRep U.U) s good)
      (A.map_sectionEval (U := valRep U.U) 0 good) x e
    rw [← germAt_map]
    rw [show ((restrictBasis (sectionsF A)).map f.op).f n s = 0 from atPt_ext h, map_zero]
  · intro s
    obtain ⟨U,x,t,ht,rfl⟩ := (A.sheets n).exists_good s
    exact ⟨(germAt (restrictBasis (sectionsF A)) U p x).f n
      (A.mkSection (U := valRep U.U) t (by
        change (valSheets U.U).Map _ _
        rw [valSheets_open]
        exact ht.map)), rfl⟩

lemma stalkEval_unit (p : ValPt K) :
    (stalkEval (associated P).god p).comp ((assocMap (unit P)).app p) =
      (associated P).augment.app p := by
  ext n s
  obtain ⟨U,x,s,rfl⟩ := germAt_surj _ _ s
  rfl

lemma qiso_assoc_unit_of_augment (h : (associated P).augment.Qiso) :
    (assocMap (unit P)).Qiso := by
  intro p
  apply (Cx.Hom.qiso_of_bijective _ (stalkEval_bijective (associated P).god p)).cancel_left
  exact (stalkEval_unit P p).symm ▸ h p

end OAI.NumberTheory.Transcendence.Deligne
