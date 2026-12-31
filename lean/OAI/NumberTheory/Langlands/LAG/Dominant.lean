module

public import OAI.NumberTheory.Langlands.LAG.Group
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! # A dominant affine group homomorphism is onto -/

public section
set_option autoImplicit false
namespace OAI.NumberTheory.Langlands.LAG
open Function Set
open scoped TensorProduct

section
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable [Nontrivial A]

open PrimeSpectrum in
private lemma joint [Algebra A B] [Algebra A C]
    (hb : Injective (algebraMap A B)) (hc : Injective (algebraMap A C)) :
    Nontrivial (B ⊗[A] C) := by
  obtain ⟨m,hm⟩ := Ideal.exists_maximal A
  obtain ⟨I,hI,-⟩ := Ideal.exists_minimalPrimes_le (J := m) bot_le
  have : I.IsPrime := hI.1.1
  let p : PrimeSpectrum A := ⟨I,hI.1.1⟩
  let k := p.asIdeal.ResidueField
  have aux {D : Type} [CommRing D] [Algebra A D] (h : Injective (algebraMap A D)) :
      Nontrivial (k ⊗[A] D) := by
    refine (nontrivial_iff_mem_rangeComap p).mpr
      ((denseRange_comap_iff_minimalPrimes _).mp ?_ I hI)
    rw [denseRange_comap_iff_ker_le_nilRadical, (RingHom.injective_iff_ker_eq_bot _).mp h]
    exact bot_le
  have := aux hb
  have := aux hc
  have := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left
    k (k ⊗[A] B) (k ⊗[A] C) (algebraMap k (k ⊗[A] C)).injective
  have nt := (TensorProduct.AlgebraTensorModule.distribBaseChange A k B C).surjective.nontrivial
  exact (Algebra.TensorProduct.includeRight (R := A) (A := k)).toRingHom.domain_nontrivial

variable {k : Type} [Field k] [IsAlgClosed k]

private lemma closed_point {D : Type} [CommRing D] [Algebra k D] [Nontrivial D]
    [Algebra.FiniteType k D] : Nonempty (D →ₐ[k] k) := by
  obtain ⟨m,hm⟩ := Ideal.exists_maximal D
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k (D ⧸ m)
  exact ⟨IsAlgClosed.lift.comp (Ideal.Quotient.mkₐ k m)⟩

private lemma joint_point [Algebra k A] [Algebra k B] [Algebra k C]
    [Algebra.FiniteType k B] [Algebra.FiniteType k C]
    (f : A →ₐ[k] B) (g : A →ₐ[k] C) (hf : Injective f) (hg : Injective g) :
    ∃ (x : B →ₐ[k] k) (y : C →ₐ[k] k), ∀ a, x (f a) = y (g a) := by
  let := f.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq fun z => (f.commutes z).symm
  have : IsScalarTower k A C := .of_algebraMap_eq fun z => (g.commutes z).symm
  have := Algebra.FiniteType.of_restrictScalars_finiteType k A C
  have : Algebra.FiniteType k (B ⊗[A] C) :=
    .trans (S := B) inferInstance inferInstance
  have : Nontrivial (B ⊗[A] C) := joint hf hg
  obtain ⟨z⟩ := closed_point (k := k) (D := B ⊗[A] C)
  let i : B →ₐ[A] B ⊗[A] C := Algebra.TensorProduct.includeLeft
  let j : C →ₐ[A] B ⊗[A] C := Algebra.TensorProduct.includeRight
  exact ⟨z.comp (i.restrictScalars k), z.comp (j.restrictScalars k),
    fun a => congrArg z ((i.commutes a).trans (j.commutes a).symm)⟩
end

lemma surjective_of_dominant {k G H : Type} [Field k] [IsAlgClosed k]
    [Group G] [Group H] [Coord k G] [Coord k H]
    [Affine k G] [Affine k H] [RegularGroup k H]
    (f : G →* H) (hf : Regular k f) (hd : ZDense k (Set.range f)) :
    Surjective f := by
  intro h
  let t : H → H := fun x => h * x
  have ht : Regular k t := regular_const.mul regular_id
  have dt : ZDense k (Set.range (t ∘ f)) := by
    rw [range_comp]
    apply hd.image ht (zDense_range_of_surjective _)
    exact fun y => ⟨_,mul_inv_cancel_left h y⟩
  have := finiteType_coord k G
  obtain ⟨x,y,e⟩ := joint_point _ _
    (hf.pull_injective_iff.mpr hd)
    ((ht.comp hf).pull_injective_iff.mpr dt)
  obtain ⟨a,rfl⟩ := Affine.point_surjective x
  obtain ⟨b,rfl⟩ := Affine.point_surjective y
  have he : f a = h * f b :=
    (point_bijective k H).1 (AlgHom.ext e)
  exact ⟨a / b, by rw [map_div,he,mul_div_cancel_right]⟩

end OAI.NumberTheory.Langlands.LAG
