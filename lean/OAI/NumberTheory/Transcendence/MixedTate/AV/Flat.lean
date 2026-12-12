module

public import OAI.NumberTheory.Transcendence.Geo.Point.Aff
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-!
# Faithfully flat descent

* Descend a point along an affine faithfully flat map.
* For an affine faithfully flat morphism, a point lifts after some
  faithfully flat scalar extension.
* Additive descent (degree one of the Amitsur complex).
-/

@[expose] public section
noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace AlgebraicGeometry

universe u

variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]

lemma Sp.faithfullyFlat_iff :
    Module.FaithfullyFlat R B ↔
      Flat (Sp.map (algebraMap R B)) ∧ Surjective (Sp.map (algebraMap R B)) :=
  RingHom.faithfullyFlat_algebraMap_iff.symm.trans
    (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap R B))).symm

section

variable (R B) [Module.FaithfullyFlat R B]

lemma Sp.faithfullyFlat_effectiveEpi : EffectiveEpi (Sp.map (algebraMap R B)) := by
  obtain ⟨_,_⟩ := Sp.faithfullyFlat_iff.mp ‹Module.FaithfullyFlat R B›
  infer_instance

variable {X : Scheme.{u}}

lemma Scheme.pt.faithfullyFlat_injective :
    Function.Injective (fun x : X.pt R => x.map (algebraMap R B)) :=
  have := Sp.faithfullyFlat_effectiveEpi R B
  fun _ _ e => pt.ext ((cancel_epi _).mp (congrArg pt.hom e))

variable {B}
open Algebra.TensorProduct

lemma Scheme.pt.faithfullyFlat_desc (x : X.pt B)
    (h : x.map ((includeLeft (S := R)).toRingHom : B →+* B ⊗[R] B) =
      x.map includeRight.toRingHom) :
    ∃ y : X.pt R, y.map (algebraMap R B) = x := by
  have := Sp.faithfullyFlat_effectiveEpi R B
  have w : Sp.map (algebraMap B (B ⊗[R] B)) ≫ x.hom =
      Sp.map includeRight.toRingHom ≫ x.hom := congrArg pt.hom h
  refine ⟨⟨_⟩, pt.ext (EffectiveEpi.fac _ x.hom ?_)⟩
  intro Z f g e
  have pb := Sp.pb_tensor R B B
  simpa using congrArg (pb.lift f g e ≫ ·) w

end

open Limits

lemma Scheme.Hom.exists_pt_faithfullyFlat {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsAffineHom f] [Flat f] [Surjective f] (y : Y.pt R) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B) (_ : Module.FaithfullyFlat R B)
      (x : X.pt B), f.pt x = y.map (algebraMap R B) := by
  have := isAffine_of_isAffineHom (pullback.snd f y.hom)
  let B := Γ(pullback f y.hom, ⊤)
  let i : Sp B ⟶ pullback f y.hom := (pullback f y.hom).isoSpec.inv
  have : IsIso i := inferInstanceAs (IsIso (pullback f y.hom).isoSpec.inv)
  let q : (Sp R).pt B := ⟨i ≫ pullback.snd _ _⟩
  let : Algebra R B := q.toRingHom.toAlgebra
  have e : Sp.map (algebraMap R B) = i ≫ pullback.snd _ _ :=
    congrArg pt.hom (show Sp.pt q.toRingHom = q by simp)
  exact ⟨B, _, inferInstance, Sp.faithfullyFlat_iff.mpr (by rw [e]; constructor <;> infer_instance),
    ⟨i ≫ pullback.fst _ _⟩,
    pt.ext (by
      change (i ≫ pullback.fst _ _) ≫ f = Sp.map _ ≫ _
      rw [Category.assoc, pullback.condition, e, Category.assoc])⟩

end AlgebraicGeometry

namespace Module.FaithfullyFlat

universe u

variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] [FaithfullyFlat R B]

lemma mem_range_of_tmul {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] {f : M →ₗ[R] N} {x : N}
    (h : (1 : B) ⊗ₜ[R] x ∈ (f.lTensor B).range) : x ∈ f.range := by
  have hq (y : B ⊗[R] M) : (f.range.mkQ.lTensor B) (f.lTensor B y) = 0 := by
    induction y with
    | tmul b m =>
      have : f.range.mkQ (f m) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,rfl⟩
      rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, this, TensorProduct.tmul_zero]
    | add => simp_all
  rw [← Submodule.Quotient.mk_eq_zero]
  apply FaithfullyFlat.tensorProduct_mk_injective (B := B) (A := R)
  obtain ⟨y,hy⟩ := h
  simpa [hy] using hq y

open Algebra.TensorProduct

/-- Any additive cocycle is a coboundary (tested on the universal pair). -/
lemma additive_cocycle
    (c : ∀ {A : Type u} [CommRing A] [Algebra R A], (B →ₐ[R] A) → (B →ₐ[R] A) → A)
    (hn : ∀ {A A' : Type u} [CommRing A] [CommRing A'] [Algebra R A] [Algebra R A']
      (f g : B →ₐ[R] A) (k : A →ₐ[R] A'), k (c f g) = c (k.comp f) (k.comp g))
    (hc : ∀ {A : Type u} [CommRing A] [Algebra R A] (f g h : B →ₐ[R] A),
      c f g + c g h = c f h) :
    ∃ x : B, includeRight x - (includeLeft (S := R)) x =
      c (includeLeft : B →ₐ[R] B ⊗[R] B) includeRight := by
  let l : B →ₐ[R] B ⊗[R] B := includeLeft
  let r : B →ₐ[R] B ⊗[R] B := includeRight
  let d := r.toLinearMap - l.toLinearMap
  change c l r ∈ d.range
  apply mem_range_of_tmul (B := B)
  refine ⟨c l r, ?_⟩
  rw [show d = _ - _ from rfl, LinearMap.lTensor_sub, LinearMap.sub_apply]
  change map (AlgHom.id R B) r (c l r) - map (AlgHom.id R B) l (c l r) =
    includeRight (c l r)
  unfold l r
  rw [hn, hn, hn, map_comp_includeLeft, map_comp_includeRight,
    map_comp_includeLeft, map_comp_includeRight]
  exact (sub_eq_iff_eq_add'.mpr (hc _ _ _).symm)

end Module.FaithfullyFlat
