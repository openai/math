module

public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Global
public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Near
public import OAI.NumberTheory.Transcendence.MixedTate.BG.Aff
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Étale-local acyclicity globalizes. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.DAK

open CategoryTheory AlgebraicGeometry Opposite BG

variable {k : Type} [Field k] {A B : Aff k} {P : CommRingCat.{0} ⥤ Cx.{0}}

def gammaAff (A : Aff k) : (gammaF k).obj (op A.sp) ≅ .of A.R :=
  Scheme.ΓSpecIso _

lemma gammaAff_nat (f : A ⟶ B) :
    (gammaF k).map f.sp.op ≫ (gammaAff B).hom = (gammaAff A).hom ≫ (Aff.ring k).map f :=
  Scheme.ΓSpecIso_naturality _

def atAff (P : CommRingCat.{0} ⥤ Cx.{0}) (A : Aff k) :
    (globalize k P).obj (op A.sp) ≅ P.obj (.of A.R) :=
  P.mapIso (gammaAff A)

lemma atAff_nat (f : A ⟶ B) :
    (globalize k P).map f.sp.op ≫ (atAff P B).hom =
    (atAff P A).hom ≫ P.map ((Aff.ring k).map f) := by
  exact (P.map_comp ..).symm.trans ((congrArg P.map (gammaAff_nat f)).trans (P.map_comp ..))

lemma aff_neighborhood (X : SmFT k) (p : X.X) :
    ∃ (A : Aff k) (f : A.sp ⟶ X) (q : A.sp.X), Etale f.base.hom ∧ f.base.hom q = p := by
  obtain ⟨R, f, hf, q, rfl⟩ := Scheme.exists_Spec_apply_eq p
  have sm : (Sp.pre (f ≫ X.π)).Smooth :=
    (Aff.smooth_sp _).mp (by rw [Sp.map_pre]; infer_instance)
  refine ⟨Aff.of R _ sm, ⟨⟨f,(Sp.map_pre _).symm⟩⟩, q, (inferInstance : Etale f), rfl⟩

lemma EtNull.globalize_near [CharZero k] (h : EtNull P) (X : SmFT k) (p : X.X)
    (i) (x : ((globalize k P).obj (op X)).H i) :
    ∃ (Y : SmFT k) (f : Y ⟶ X) (q : Y.X), Etale f.base.hom ∧ f.base.hom q = p ∧
      ((globalize k P).map f.op).H i x = 0 := by
  obtain ⟨A, u, (a : PrimeSpectrum A.R), eu, rfl⟩ := aff_neighborhood X p
  let L := a.asIdeal.ResidueField
  let v := (algebraMap L (AlgebraicClosure L)).comp (algebraMap A.R L)
  have hv : RingHom.ker v = a.asIdeal :=
    (RingHom.ker_comp_of_injective _ (algebraMap L _).injective).trans
      (Ideal.ker_algebraMap_residueField _)
  have : CharZero (AlgebraicClosure L) := charZero_of_injective_ringHom (v.comp A.base).injective
  obtain ⟨S,f,ef,⟨w,hw⟩,killed⟩ := h v i ((atAff P A).hom.H i (((globalize k P).map u.op).H i x))
  let B := A.extEt f.hom ef
  let t : A ⟶ B := Aff.toEt f.hom ef
  let b : PrimeSpectrum S := ⟨RingHom.ker w, RingHom.ker_isPrime w⟩
  have : Etale t.sp.base.hom := (Aff.etale_sp _).mpr ef
  have tb : t.sp.base.hom b = a := by
    refine PrimeSpectrum.ext ?_
    exact (congrArg RingHom.ker hw).trans hv
  refine ⟨B.sp,t.sp ≫ u,b,
    (inferInstance : Etale (t.sp.base.hom ≫ u.base.hom)),congrArg u.base.hom tb,?_⟩
  apply (Cx.iso_qiso (atAff P B) i).1
  rw [map_zero, ← AddMonoidHom.comp_apply, ← Cx.comp_H, op_comp,
    Functor.map_comp, Category.assoc, atAff_nat, Cx.comp_H, Cx.comp_H]
  exact killed

end OAI.NumberTheory.Transcendence.MixedTate.DAK
