module

public import OAI.NumberTheory.Transcendence.Curves.AlgebraDefs
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Defs
public import OAI.NumberTheory.Transcendence.Geo.Point.Aff
import OAI.NumberTheory.Transcendence.Geo.Point.Residue
import OAI.NumberTheory.Transcendence.Geo.Smooth.Rdim
import Mathlib.RingTheory.Etale.Kaehler

/-! # Smooth affine curves: ring/scheme bridge -/

public section

open KaehlerDifferential Module
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Sp

variable (R A R' A' : Type u) [CommRing R] [CommRing A] [CommRing R'] [CommRing A']

private lemma finrank_tensor_congr [Algebra R A] [Algebra R A']
    (e : A ≃ₐ[R] A') (M : Type u) [AddCommGroup M] [Module R M] :
    finrank A (A ⊗[R] M) = finrank A' (A' ⊗[R] M) := by
  apply congrArg Cardinal.toNat
  let E := TensorProduct.congr e.toLinearEquiv (LinearEquiv.refl R M)
  refine rank_eq_of_equiv_equiv e E.toAddEquiv e.bijective ?_
  intro a x
  change E (a • x) = e a • E x
  induction x with
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  | tmul b m => simp [E, TensorProduct.smul_tmul']

private lemma change_left [Algebra R R'] [Algebra R A] [Algebra R' A] [IsScalarTower R R' A]
    [Algebra.FormallyUnramified R R'] :
    finrank A Ω[A⁄R] = finrank A Ω[A⁄R'] := by
  refine LinearEquiv.finrank_eq (LinearEquiv.ofBijective
    (KaehlerDifferential.map R R' A A) ⟨?_, map_surjective R R' A⟩)
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y,rfl⟩ := (exact_mapBaseChange_map R R' A x).mp hx
  rw [show y = 0 from Subsingleton.elim .., map_zero]

set_option backward.isDefEq.respectTransparency false in
lemma rdim_map [Algebra R A] (x : Sp A) :
    (Sp.map (algebraMap R A)).rdim x = rankAtStalk (R := A) Ω[A⁄R] x := by
  let f := Sp.map (algebraMap R A)
  let y := f x
  let Ax := (Sp A).Os x
  let Ry := (Sp R).Os y
  let fx : Ry →+* Ax := f.mapOs x
  let : Algebra A Ax := ((Sp A).ptOs x).toRingHom.toAlgebra
  let : Algebra R Ry := ((Sp R).ptOs y).toRingHom.toAlgebra
  let : Algebra Ry Ax := fx.toAlgebra
  let : Algebra R Ax := ((algebraMap A Ax).comp (algebraMap R A)).toAlgebra
  let : IsScalarTower R A Ax := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsScalarTower R Ry Ax := IsScalarTower.of_algebraMap_eq fun r => by
    change ((Sp A).ptOs x).toRingHom (algebraMap R A r) = f.spCoord r x
    rw [Scheme.Hom.spCoord_apply]
    dsimp only [f]
    rw [Sp.map_pt, Sp.toRingHom_pt]
    rfl
  have : IsLocalization (x.asIdeal : Ideal A).primeCompl Ax := isLocalization_ptOs x
  have : IsLocalization (y.asIdeal : Ideal R).primeCompl Ry := isLocalization_ptOs y
  have hA : Algebra.FormallyEtale A Ax := .of_isLocalization x.asIdeal.primeCompl
  have hR : Algebra.FormallyEtale R Ry := .of_isLocalization y.asIdeal.primeCompl
  erw [rankAtStalk_eq_finrank_tensorProduct]
  change finrank Ax Ω[Ax⁄Ry] = _
  rw [← change_left R Ax Ry,
    ← (tensorKaehlerEquivOfFormallyEtale R A Ax).finrank_eq]
  exact finrank_tensor_congr A _ _ { osEquiv x with commutes' := osEquiv_ptOs x } _

end AlgebraicGeometry.Sp

namespace OAI.NumberTheory.Transcendence.Curves
open AlgebraicGeometry SFT

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]

lemma smoothCurve_iff_sp :
    SmoothCurve k A ↔ Smooth (Sp.map (algebraMap k A)) ∧
      ∀ x, (Sp.map (algebraMap k A)).rdim x = 1 := by
  simp only [Sp.rdim_map]
  rw [Sp.map, HasRingHomProperty.Spec_iff (P := @Smooth)]
  change _ ↔ (algebraMap k A).Smooth ∧ _
  rw [RingHom.smooth_algebraMap]
  constructor
  · intro h
    exact ⟨h.toSmooth, fun x => congrFun h.rankAtStalk x⟩
  · rintro ⟨hs,h⟩
    exact { rankAtStalk := funext h }

lemma smoothCurve_iff_aff [Algebra.FiniteType k A] :
    SmoothCurve k A ↔ Smooth (aff k A).π ∧ ∀ x, (aff k A).π.rdim x = 1 :=
  smoothCurve_iff_sp

lemma SmoothCurve.smooth_aff (k A : Type u) [Field k] [CommRing A] [Algebra k A]
    [h : SmoothCurve k A] : Smooth (aff k A).π :=
  (smoothCurve_iff_aff.mp h).1

lemma SmoothCurve.rdim_aff [h : SmoothCurve k A] (x : (aff k A).X) :
    (aff k A).π.rdim x = 1 :=
  (smoothCurve_iff_aff.mp h).2 x

open CategoryTheory in
lemma exists_aff_curve (X : SchFT k) [IsAffine X.X] [Smooth X.π]
    (hd : ∀ x, X.π.rdim x = 1) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A) (_ : SmoothCurve k A),
      Nonempty (X ≅ aff k A) := by
  obtain ⟨A, _, _, _, ⟨e⟩⟩ := X.exists_aff
  have : SmoothCurve k A := by
    rw [smoothCurve_iff_aff, ← e.inv.over]
    refine ⟨inferInstance, fun x => ?_⟩
    rw [Scheme.Hom.rdim_comp, Scheme.Hom.rdim_of_etale, hd, zero_add]
  exact ⟨A, _, _, this, ⟨e⟩⟩

end OAI.NumberTheory.Transcendence.Curves
