module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedBase
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.RingTheory.Flat.Basic


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open Polynomial
open scoped TensorProduct

/-- Family of punctured affine lines. -/
@[ext]
structure PuncturedLineData (A : Type) [CommRing A] where
  holes : Finset A
  aux : A
  sep : ∀ i ∈ holes, ∀ j ∈ holes, i ≠ j → IsUnit (i - j)
  clear : ∀ i ∈ holes, IsUnit (aux - i)

/-- The same syntax for use over a Hall. -/
abbrev Cage (H : Hall) := PuncturedLineData H.A

namespace PuncturedLineData

variable {A A' : Type} [CommRing A] [CommRing A'] (C : PuncturedLineData A)

def cusp : Prop := 0 ∈ C.holes

def large : Prop := 2 ≤ C.holes.card

def divisor : A[X] := ∏ i ∈ C.holes, (X - Polynomial.C i)

lemma divisor_monic : C.divisor.Monic :=
  monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)

/-- Coordinate ring, defined as localization of the polynomial algebra.
Algebra instances via localization (so as there, beware instance diamonds
especially if specializing scalars to ℤ). -/
def B : Type := Localization.Away C.divisor

instance : CommRing C.B := inferInstanceAs (CommRing (Localization.Away _))

instance {R : Type*} [CommSemiring R] [Algebra R A[X]] : Algebra R C.B :=
  inferInstanceAs (Algebra R (Localization.Away C.divisor))

instance {R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] [Algebra R A[X]] [Algebra S A[X]] [IsScalarTower R S A[X]] :
    IsScalarTower R S C.B :=
  inferInstanceAs (IsScalarTower R S (Localization.Away C.divisor))

instance : IsLocalization.Away C.divisor C.B :=
  inferInstanceAs (IsLocalization.Away C.divisor (Localization.Away C.divisor))

instance : Algebra.Smooth A[X] C.B := .of_isLocalization_Away C.divisor

instance : Algebra.Smooth A C.B := by
  have : Algebra.Smooth A A[X] := .mk
  exact .comp A A[X] C.B

instance [Algebra ℚ A] [Algebra.Smooth ℚ A] : Algebra.Smooth ℚ C.B := .comp ℚ A C.B

instance [IsDomain A] : IsDomain C.B :=
  IsLocalization.isDomain_of_le_nonZeroDivisors _
    (powers_le_nonZeroDivisors_of_noZeroDivisors C.divisor_monic.ne_zero)

def w : C.B := algebraMap A[X] _ X

variable {R S : Type*} [CommRing R] [CommRing S]

lemma divisor_unit_iff (x : A →+* R) (z : R) :
    IsUnit (C.divisor.eval₂ x z) ↔ ∀ i ∈ C.holes, IsUnit (z - x i) := by
  simp only [divisor, eval₂_finsetProd, IsUnit.prod_iff, eval₂_sub, eval₂_X, eval₂_C]

lemma w_clear : ∀ i ∈ C.holes, IsUnit (C.w - algebraMap A _ i) := by
  rw [← divisor_unit_iff]
  have : C.divisor.eval₂ (algebraMap A _) C.w =
      algebraMap A[X] C.B C.divisor :=
    eval₂_algebraMap_X _ (IsScalarTower.toAlgHom ..)
  rw [this]
  exact IsLocalization.Away.algebraMap_isUnit C.divisor

lemma hom_ext {f g : C.B →+* R}
    (ha : ∀ r : A, f (algebraMap A _ r) = g (algebraMap A _ r))
    (hw : f C.w = g C.w) : f = g := by
  apply IsLocalization.ringHom_ext (Submonoid.powers C.divisor)
  refine Polynomial.ringHom_ext (fun r => ?_) hw
  rw [RingHom.comp_apply, RingHom.comp_apply, ← Polynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply]
  exact ha r

/-- Specify a point by its projection and its w coordinate. -/
def ptHom (x : A →+* R) (z : R) (hz : ∀ i ∈ C.holes, IsUnit (z - x i)) : C.B →+* R :=
  IsLocalization.Away.lift C.divisor (g := eval₂RingHom x z)
    ((C.divisor_unit_iff x z).mpr hz)

lemma ptHom_poly (x : A →+* R) (z : R) (hz) (p : A[X]) :
    C.ptHom x z hz (algebraMap A[X] _ p) = p.eval₂ x z :=
  IsLocalization.Away.lift_eq (g := eval₂RingHom x z) C.divisor _ _

@[simp] lemma ptHom_base (x : A →+* R) (z : R) (hz) (r : A) :
    C.ptHom x z hz (algebraMap A _ r) = x r := by
  rw [IsScalarTower.algebraMap_apply A A[X], ptHom_poly, Polynomial.algebraMap_eq, eval₂_C]

@[simp] lemma ptHom_w (x : A →+* R) (z : R) (hz) :
    C.ptHom x z hz C.w = z := by rw [w, ptHom_poly, eval₂_X]

lemma ptHom_comp (g : R →+* S) (x : A →+* R) (z : R) (hz) :
    g.comp (C.ptHom x z hz) =
    C.ptHom (g.comp x) (g z) (by
      rintro i hi
      rw [RingHom.comp_apply, ← map_sub]
      exact (hz i hi).map g) := by
  apply C.hom_ext <;> simp

/-- Auxiliary section. -/
def retraction : C.B →+* A := C.ptHom (.id _) C.aux C.clear

@[simp] lemma retraction_base (r : A) : C.retraction (algebraMap A _ r) = r := C.ptHom_base _ _ _ _

@[simp] lemma retraction_w : C.retraction C.w = C.aux := C.ptHom_w ..

section Map

open Classical

/-- Pull back the cage along a map of base rings. -/
def map (f : A →+* A') : PuncturedLineData A' where
  holes := C.holes.image f
  aux := f C.aux
  sep := by
    simp only [Finset.mem_image]
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ h
    rw [← map_sub]
    exact (C.sep i hi j hj (ne_of_apply_ne f h)).map f
  clear := by
    simp only [Finset.mem_image]
    rintro _ ⟨i, hi, rfl⟩
    rw [← map_sub]
    exact (C.clear i hi).map f

@[simp] lemma map_aux (f : A →+* A') : (C.map f).aux = f C.aux := rfl

lemma map_holes (f : A →+* A') [DecidableEq A'] :
    (C.map f).holes = C.holes.image f := by
  ext x
  simp only [map, Finset.mem_image]

lemma mem_map_iff {f : A →+* A'} {j : A'} :
    j ∈ (C.map f).holes ↔ ∃ i ∈ C.holes, f i = j := Finset.mem_image

lemma map_cusp (f : A →+* A') (hz : C.cusp) : (C.map f).cusp :=
  C.mem_map_iff.mpr ⟨_, hz, map_zero f⟩

lemma injOn_holes (f : A →+* R) [Nontrivial R] :
    Set.InjOn f (C.holes : Set A) := by
  intro i hi j hj he
  by_contra! hn
  exact ((C.sep _ hi _ hj hn).map f).ne_zero (by rw [map_sub, he, sub_self])

lemma map_card [Nontrivial A'] (f : A →+* A') :
    (C.map f).holes.card = C.holes.card :=
  Finset.card_image_of_injOn (C.injOn_holes f)

lemma map_divisor (f : A →+* A') :
    (C.map f).divisor = C.divisor.map f := by
  nontriviality A'
  rw [divisor, divisor, map_holes, Finset.prod_image (C.injOn_holes f)]
  rw [Polynomial.map_prod]
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]

/-- Map on coordinate rings, over `f` and preserving w. -/
def mapB (f : A →+* A') : C.B →+* (C.map f).B :=
  C.ptHom ((algebraMap A' _).comp f) (C.map f).w
    (fun _ hi => (C.map f).w_clear _ (C.mem_map_iff.mpr ⟨_, hi, rfl⟩))

@[simp] lemma mapB_base (f : A →+* A') (r : A) :
    C.mapB f (algebraMap A _ r) = algebraMap A' _ (f r) := C.ptHom_base _ _ _ _

@[simp] lemma mapB_w (f : A →+* A') : C.mapB f C.w = (C.map f).w := C.ptHom_w ..

lemma mapB_retraction (f : A →+* A') :
    (C.map f).retraction.comp (C.mapB f) = f.comp C.retraction := by
  apply C.hom_ext <;> simp

end Map

end PuncturedLineData

namespace Cage

variable {H J : Hall} (C : Cage H)

open Algebra.TensorProduct in
lemma geometric (F : Type) [Field F] [Algebra H.E F] :
    IsDomain (C.B ⊗[H.E] F) := by
  have : IsDomain (F ⊗[H.E] H.A) :=
    (Algebra.TensorProduct.comm H.E F H.A).toMulEquiv.isDomain_iff.mpr (H.geometric F)
  have : IsDomain (F ⊗[H.E] H.A[X]) := by
    refine (Algebra.TensorProduct.congr (AlgEquiv.refl : F ≃ₐ[H.E] F)
      (polyEquivTensor H.E H.A)).toMulEquiv.isDomain_iff.mpr ?_
    refine (Algebra.TensorProduct.assoc H.E H.E H.E F H.A H.E[X]).toMulEquiv.isDomain_iff.mp ?_
    exact (polyEquivTensor H.E (F ⊗[H.E] H.A)).toMulEquiv.isDomain_iff.mp inferInstance
  have hn : (1 : F) ⊗ₜ[H.E] C.divisor ≠ 0 :=
    (map_ne_zero_iff includeRight (includeRight_injective (algebraMap H.E F).injective)).mpr
      C.divisor_monic.ne_zero
  refine (Algebra.TensorProduct.comm H.E C.B F).toMulEquiv.isDomain_iff.mpr ?_
  refine (IsLocalization.Away.tensorProductEquivTMulRight H.E F C.divisor C.B
    ).toMulEquiv.isDomain_iff.mpr ?_
  exact IsLocalization.isDomain_of_le_nonZeroDivisors _
    (powers_le_nonZeroDivisors_of_noZeroDivisors hn)

/-- Total space, anchored by auxiliary section. This unfolds at
instances transparency, so mixed use works pretty well. For typeclass
synthesis try staying within one layer (ring `C.B` and field `H.E` for
`PuncturedLineData` results/instances, versus ring `C.W.A` and field `C.W.E`
for the `Hall` interface). E.g. use `algebraMap H.A C.B` rather than
`algebraMap H.A C.W.A`. -/
@[implicit_reducible] def W : Hall where
  E := H.E
  A := C.B
  smooth := .comp H.E H.A C.B
  geometric := C.geometric
  a :=
    ⟨H.a.toRingHom.comp C.retraction, fun r => by
      rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply H.E H.A, C.retraction_base]
      exact H.a.commutes r⟩

def baseHom : Hom C.W H where
  ψ := algebraMap H.A C.B
  le := le_rfl
  comm r := (IsScalarTower.algebraMap_apply H.E H.A C.B r).symm

def originHom : Hom H C.W where
  ψ := C.retraction
  le := le_rfl
  comm r := by
    change C.retraction (algebraMap H.E C.B r) = algebraMap H.E H.A r
    rw [IsScalarTower.algebraMap_apply H.E H.A, C.retraction_base]

lemma originHom_w : C.originHom.ψ C.w = C.aux := C.retraction_w

lemma retract : C.baseHom.comp C.originHom = Hom.id H := by
  ext r
  exact C.retraction_base r

lemma originHom_anchored : C.originHom.Anchored := rfl

lemma baseHom_anchored : C.baseHom.Anchored := by
  change (C.baseHom.comp C.originHom).pt H.a = H.a
  rw [retract]
  rfl

def pt (x : H.Pt) (z : ℂ) (h : ∀ i ∈ C.holes, z ≠ x i) : C.W.Pt where
  toRingHom := C.ptHom x.toRingHom z fun i hi =>
    isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (h i hi))
  commutes' r := by
    rw [show algebraMap C.W.E C.W.A r = _ from IsScalarTower.algebraMap_apply H.E H.A C.B r,
      C.ptHom_base]
    exact x.commutes _

@[simp] lemma ptBase (x : H.Pt) (z : ℂ) (h) :
    C.baseHom.pt (C.pt x z h) = x := by
  ext r
  exact C.ptHom_base x.toRingHom z
    (fun i hi => isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (h i hi))) r

@[simp] lemma ptW (x : H.Pt) (z : ℂ) (h) :
    C.pt x z h C.w = z :=
  C.ptHom_w x.toRingHom z
    (fun i hi => isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (h i hi)))

lemma pt_clear (x : C.W.Pt) :
    ∀ i ∈ C.holes, x C.w ≠ C.baseHom.pt x i := by
  intro i hi
  have := ((C.w_clear _ hi).map x.toRingHom).ne_zero
  rw [map_sub] at this
  exact sub_ne_zero.mp this

lemma pt_ext {x y : C.W.Pt} (hb : C.baseHom.pt x = C.baseHom.pt y) (hw : x C.w = y C.w) :
    x = y := by
  have e : x.toRingHom = y.toRingHom :=
    C.hom_ext (fun r => DFunLike.congr_fun hb r) hw
  ext r
  exact DFunLike.congr_fun e r

@[simp] lemma pt_self (x : C.W.Pt) :
    C.pt (C.baseHom.pt x) (x C.w) (C.pt_clear x) = x :=
  C.pt_ext (C.ptBase ..) (C.ptW ..)

@[implicit_reducible] def pull (f : Hom J H) : Cage J := C.map f.ψ

def pullHom (f : Hom J H) : Hom (C.pull f).W C.W where
  ψ := C.mapB f.ψ
  le := f.le
  comm r := by
    change C.mapB _ (algebraMap H.E C.B r) =
      algebraMap J.E (C.map f.ψ).B (IntermediateField.inclusion f.le r)
    rw [IsScalarTower.algebraMap_apply H.E H.A, C.mapB_base, f.comm,
      ← IsScalarTower.algebraMap_apply]

lemma pullHom_base (f : Hom J H) :
    C.baseHom.comp (C.pullHom f) = f.comp (C.pull f).baseHom := by
  ext r
  exact C.mapB_base _ _

lemma pullHom_origin (f : Hom J H) :
    (C.pullHom f).comp (C.pull f).originHom = C.originHom.comp f :=
  Hom.ext (C.mapB_retraction _)

lemma pullHom_w (f : Hom J H) :
    (C.pullHom f).ψ C.w = (C.pull f).w := C.mapB_w _

lemma pullHom_anchored {f : Hom J H} (hf : f.Anchored) : (C.pullHom f).Anchored := by
  change ((C.pullHom f).comp (C.pull f).originHom).pt J.a = _
  rw [pullHom_origin]
  exact C.originHom_anchored.comp hf

end Cage

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
