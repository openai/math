module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Torsor
import OAI.NumberTheory.Transcendence.MixedTate.AV.GeomProof
import OAI.NumberTheory.Transcendence.MixedTate.AV.Flat

/-!
# Vector torsors have sections over affines
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

variable {S : Scheme.{0}} {G : AGp S} {X : SFT S}
  {R : Type} [CommRing R] {s : S.pt R}

namespace Torsor

variable (T : G.Torsor X)

lemma surjective : Surjective T.p.hom :=
  ⟨fun x => by
    obtain ⟨y,hy⟩ := T.surj ⟨X.X.ptOs x,rfl⟩
    exact ⟨y.val.support, by rw [← Scheme.pt.support_pt, ← SFT.pt_val, hy]; simp⟩⟩

section

variable {B : Type} [CommRing B] [Algebra R B] [Module.FaithfullyFlat R B]
open scoped TensorProduct
open Algebra.TensorProduct

private lemma surj_vector_aux (h : G.IsVector) (x : X.pt s)
    (y : T.E.pt (s.map (algebraMap R B))) (hy : T.p.pt y = x.map (algebraMap R B)) :
    ∃ y : T.E.pt s, T.p.pt y = x := by
  obtain ⟨ι,_,⟨c⟩⟩ := h
  have e {A A' : Type} [CommRing A] [CommRing A'] [Algebra R A] [Algebra R A']
      (f : A →ₐ[R] A') :
      (s.map (algebraMap R A)).map f.toRingHom = s.map (algebraMap R A') := by
    simp
  let z {A : Type} [CommRing A] [Algebra R A] (f : B →ₐ[R] A) :=
    transferPt T.E f.toRingHom (e f) y
  have zn {A A' : Type} [CommRing A] [CommRing A'] [Algebra R A] [Algebra R A']
      (f : B →ₐ[R] A) (g : A →ₐ[R] A') :
      transferPt T.E g.toRingHom (e g) (z f) = z (g.comp f) :=
    transferPt_comp ..
  have zp {A : Type} [CommRing A] [Algebra R A] (f : B →ₐ[R] A) :
      T.p.pt (z f) = x.map (algebraMap R A) := by
    apply Subtype.ext
    simp [z,hy]
  let d {A : Type} [CommRing A] [Algebra R A] (f g : B →ₐ[R] A) :=
    T.diff (z f) (z g) (by rw [zp,zp])
  let l : B →ₐ[R] B ⊗[R] B := includeLeft
  let r : B →ₐ[R] B ⊗[R] B := includeRight
  have h (i : ι) : ∃ a : B, r a - l a = c.pt _ (d l r) i := by
    refine Module.FaithfullyFlat.additive_cocycle (fun f g => c.pt _ (d f g) i) ?_ ?_
    · intro A A' _ _ _ _ f g k
      change k.toRingHom _ = _
      rw [← c.naturality _ (e k)]
      simp only [d, map_diff, zn]
    · intro A _ _ f g k
      rw [← Pi.add_apply, ← map_add]
      simp [d]
  choose v hv using h
  let a := (c.pt (s.map (algebraMap R B))).symm v
  have hd : d l r = G.map _ (e r) a - G.map _ (e l) a := by
    apply (c.pt _).injective
    funext i
    rw [map_sub, Pi.sub_apply, c.naturality, c.naturality]
    dsimp [a]
    rw [AddEquiv.apply_symm_apply]
    exact (hv i).symm
  have he : transferPt T.E _ (e l) (T.act y (-a)) =
      transferPt T.E _ (e r) (T.act y (-a)) := by
    rw [transfer_act, transfer_act, map_neg, map_neg]
    have : T.act (z l) (G.map _ (e r) a - G.map _ (e l) a) = z r := by
      rw [← hd]
      exact T.act_diff _
    change T.act (z l) _ = T.act (z r) _
    rw [← this, act_act]
    congr 1
    abel
  obtain ⟨t,ht⟩ := Scheme.pt.faithfullyFlat_desc R (T.act y (-a)).val (congrArg Subtype.val he)
  refine ⟨⟨t,?_⟩,Subtype.ext ?_⟩
  · apply Scheme.pt.faithfullyFlat_injective R B
    dsimp only
    rw [← Scheme.pt.pt_map, ht]
    exact (T.act _ _).property
  · apply Scheme.pt.faithfullyFlat_injective R B
    change (T.p.hom.pt t).map _ = _
    rw [← Scheme.pt.pt_map, ht, ← SFT.pt_val, p_act, hy]
    rfl

end

lemma surj_vector [IsLocallyNoetherian S] (h : G.IsVector) (x : X.pt s) :
    ∃ y, T.p.pt y = x := by
  let : IsZariskiLocalAtTarget (@Smooth.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (@Smooth.{0}) (Q := RingHom.Smooth)
  let : IsZariskiLocalAtTarget (@IsAffineHom.{0}) :=
    @HasAffineProperty.instIsZariskiLocalAtTarget _ _ instHasAffinePropertyIsAffineHomIsAffine
  have := T.local_property _ h.goodAffine.1.smooth
  have := T.local_property _ h.goodAffine.2
  have := T.surjective
  obtain ⟨B,_,_,_,y,hy⟩ := T.p.hom.exists_pt_faithfullyFlat x.val
  refine T.surj_vector_aux h x ⟨y, ?_⟩ (Subtype.ext hy)
  rw [← T.p.pt_over, hy, Scheme.pt.pt_map, x.property]

end Torsor

lemma VecExt.surj [IsLocallyNoetherian S] (E : G.VecExt) (s : S.pt R) :
    Function.Surjective (E.p.pt s) := by
  intro x
  obtain ⟨y, hy⟩ := E.seq.torsor.surj_vector E.vector (G.rawEquiv _ x)
  let y' : E.total.alg.pt s := y
  exact ⟨(E.total.rawEquiv s).symm y',
    (G.rawEquiv s).injective ((alg_pt E.p y').symm.trans hy)⟩

lemma Torsor.exists_lift [IsLocallyNoetherian S] {Y : SFT S} [IsAffine Y.X]
    (T : G.Torsor X) (h : G.IsVector) (j : Y ⟶ X) :
    ∃ σ, σ ≫ T.p = j := by
  let i := Y.X.isoSpec
  obtain ⟨y,hy⟩ := T.surj_vector h ⟨⟨i.inv ≫ j.hom⟩, rfl⟩
  have w : (i.hom ≫ y.val.hom) ≫ T.p.hom = j.hom := by
    have e : y.val.hom ≫ T.p.hom = i.inv ≫ j.hom :=
      congrArg Scheme.pt.hom (congrArg Subtype.val hy)
    rw [Category.assoc, e, i.hom_inv_id_assoc]
  generalize (_ ≫ y.val.hom : Y.X ⟶ T.E.X) = f at w
  exact ⟨⟨_,by rw [← T.p.over, ← Category.assoc, w, j.over]⟩, SFT.Hom.ext w⟩

lemma VecExt.exists_lift_affine [IsLocallyNoetherian S] [IsAffine X.X]
    (E : G.VecExt) (j : X ⟶ G.alg) :
    ∃ σ, σ ≫ E.p.alg = j :=
  E.seq.torsor.exists_lift E.vector j

end OAI.NumberTheory.Transcendence.AGp
