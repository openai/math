module

import Mathlib.RingTheory.Localization.Integer
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Data.Finsupp.Encodable
import Mathlib.FieldTheory.IsAlgClosed.Classification
public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.Template
import OAI.NumberTheory.Transcendence.Fields.Automorphism

/-!
# Affine models over ℚ

For uniformity in algorithms it is profitable to work generically,
then spread finitely much data. Use the directed system of models of
a finitely generated field `k`.

`ModelQ k`: a finite type subalgebra with fraction field `k`.
`M.inc` the inclusion. `ModelQ.into e` transition along `e : M ≤ N`.

The order is shrinking for our purposes; i.e., needn't be literal
open immersion, but there are common dense opens. In particular if
something happens for all field-valued points of a larger model, it
happens for all points at least on some dense open of this model.

This file gives conveniences for just working with points, allowing
also image over the right definition field.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Marked

structure ModelQ (k : Type) [Field k] [CharZero k] where
  A : Subalgebra ℚ k
  [ft : Algebra.FiniteType ℚ A]
  [frac : IsFractionRing A k]

namespace ModelQ

attribute [instance] ft frac

variable {k : Type} [Field k] [CharZero k]

instance : CoeSort (ModelQ k) Type := ⟨fun M => M.A⟩

variable (M : ModelQ k)

abbrev base : BaseQ := BaseQ.of M

abbrev inc : M →+* k := algebraMap M k

lemma coe_eq (x : M) : (x : k) = M.inc x := rfl

lemma injective : Function.Injective M.inc := Subtype.val_injective

lemma ext {N : ModelQ k} (e : M.A = N.A) : M = N := by
  cases M
  cases N
  cases e
  rfl

lemma fg : M.A.FG :=
  M.A.fg_iff_finiteType.mpr M.ft

include M in
lemma countable : Countable k := by
  obtain ⟨n,f,h⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp M.ft
  have : Countable (MvPolynomial (Fin n) ℚ) := AddMonoidAlgebra.coeffEquiv.injective.countable
  have : Countable M := h.countable
  apply Function.Surjective.countable (f := (fun p : M × M => M.inc p.1 / M.inc p.2))
  intro x
  obtain ⟨a,b,_,e⟩ := IsFractionRing.div_surjective M x
  exact ⟨(a,b),e⟩

-- As in OAI.NumberTheory.Transcendence.Deep.Et.FiniteProof.
include M in
open Cardinal in
lemma complex : Nonempty (k →+* ℂ) := by
  have : Countable k := M.countable
  suffices Nonempty (k →ₐ[ℚ] ℂ) from this.map fun f => f.toRingHom
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ k
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis ℚ ℂ
  have h : ℵ₀ < #ℂ := mk_complex.symm ▸ aleph0_lt_continuum
  apply Fields.algHom_trdeg
  rw [lift_id, lift_id, ← hs.cardinalMk_eq_trdeg, ← ht.cardinalMk_eq_trdeg,
    ← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht mk_le_aleph0 h]
  exact mk_le_aleph0.trans h.le

instance : PartialOrder (ModelQ k) :=
  .lift A fun _ _ => ext _

lemma le_def {N : ModelQ k} : M ≤ N ↔ M.A ≤ N.A := Iff.rfl

variable {M} {N O : ModelQ k}

abbrev into (e : M ≤ N) : M →+* N :=
  (Subalgebra.inclusion e).toRingHom

lemma into_self : into (le_refl M) = RingHom.id M := rfl

lemma into_trans (e : M ≤ N) (f : N ≤ O) :
    into (e.trans f) = (into f).comp (into e) := rfl

lemma inc_comp (e : M ≤ N) : N.inc.comp (into e) = M.inc := rfl

lemma inc_into (e : M ≤ N) (x : M) : N.inc (into e x) = M.inc x := rfl

lemma into_injective (e : M ≤ N) : Function.Injective (into e) :=
  fun _ _ h => M.injective (congrArg N.inc h)

lemma frac_larger {B : Subalgebra ℚ k} (i : M.A ≤ B) : IsFractionRing B k := by
  apply IsFractionRing.of_field
  intro z
  obtain ⟨x,y,_,e⟩ := IsFractionRing.div_surjective M z
  exact ⟨Subalgebra.inclusion i x, Subalgebra.inclusion i y, e.symm⟩

def plus (M : ModelQ k) (B : Subalgebra ℚ k) (h : B.FG) : ModelQ k where
  A := M.A ⊔ B
  ft := Subalgebra.fg_iff_finiteType _ |>.mp (M.fg.sup h)
  frac := frac_larger (M := M) le_sup_left

instance : SemilatticeSup (ModelQ k) where
  sup M N := M.plus N.A N.fg
  le_sup_left M N := le_sup_left (a := M.A) (b := N.A)
  le_sup_right M N := le_sup_right (a := M.A) (b := N.A)
  sup_le M N O e f := @sup_le _ _ M.A N.A O.A e f

/-- Every refinement admits a section on a principal open. Here the
original model is given just by a ring. -/
lemma factor_loc (N : ModelQ k) {R : Type} [CommRing R] [Algebra ℚ R]
    [IsDomain R] [Algebra R k] [IsFractionRing R k]
    (f : R →+* N) (hf : N.inc.comp f = algebraMap R k) :
    ∃ d : R, d ≠ 0 ∧ ∃ g : N →+* Localization.Away d,
      g.comp f = algebraMap R (Localization.Away d) := by
  obtain ⟨s,hs⟩ := N.fg
  obtain ⟨⟨d,hd⟩, ha⟩ :=
    IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R) s
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  let T := Localization.Away d
  have hunit : IsUnit (algebraMap R k d) :=
    IsLocalization.map_units k (⟨d,hd⟩ : nonZeroDivisors R)
  let u : T →ₐ[ℚ] k :=
    (IsLocalization.Away.lift d hunit (S := T)).toRatAlgHom
  have hu (x : R) : u (algebraMap R T x) = algebraMap R k x :=
    IsLocalization.Away.lift_eq d hunit x
  have ui : Function.Injective u := by
    change Function.Injective (IsLocalization.Away.lift d hunit (S := T))
    unfold IsLocalization.Away.lift
    apply (IsLocalization.lift_injective_iff _).mpr
    intro x y
    exact ⟨fun h => (hu x).symm.trans ((congrArg u h).trans (hu y)),
      fun h => congrArg _ (IsFractionRing.injective R k h)⟩

  have hN : N.A ≤ u.range := by
    rw [← hs]
    apply Algebra.adjoin_le
    intro x hx
    obtain ⟨a, ha'⟩ := ha x hx
    have hai : algebraMap R k a = algebraMap R k d * x := by
      rw [← Algebra.smul_def]
      exact ha'
    refine ⟨IsLocalization.Away.invSelf d * algebraMap R T a, ?_⟩
    change u _ = x
    rw [map_mul, hu, hai, ← hu d, ← mul_assoc, ← map_mul,
      mul_comm (IsLocalization.Away.invSelf _), IsLocalization.Away.mul_invSelf, map_one, one_mul]
  let e := AlgEquiv.ofInjective u ui
  refine ⟨d, hd0,
    e.symm.toRingEquiv.toRingHom.comp (Subalgebra.inclusion hN).toRingHom, ?_⟩
  ext x
  change e.symm (Subalgebra.inclusion hN (f x)) = algebraMap R T x
  apply e.injective
  rw [e.apply_symm_apply]
  apply Subtype.ext
  change (N.inc.comp f) x = u (algebraMap R T x)
  rw [hu,hf]

lemma exists_point_extension (e : M ≤ N) :
    ∃ d : M, d ≠ 0 ∧
      ∀ {K : Type} [Field K] (t : M →+* K), t d ≠ 0 →
        ∃ t' : N →+* K, t'.comp (into e) = t := by
  obtain ⟨d,hd,g,hg⟩ := N.factor_loc (into e) rfl
  refine ⟨d,hd,?_⟩
  intro K _ t ht
  refine ⟨(IsLocalization.Away.lift d (isUnit_iff_ne_zero.mpr ht)).comp g, ?_⟩
  rw [RingHom.comp_assoc,hg]
  exact RingHom.ext (IsLocalization.Away.lift_eq d (isUnit_iff_ne_zero.mpr ht))

variable (M)

lemma exists_contains (s : Set k) (hs : s.Finite) :
    ∃ N : ModelQ k, M ≤ N ∧ s ⊆ N.A := by
  let B := Algebra.adjoin ℚ s
  let hB : B.FG :=
    B.fg_iff_finiteType.mpr (Algebra.FiniteType.adjoin_of_finite hs)
  let N := M.plus B hB
  exact ⟨N, le_sup_left (a := M.A) (b := B),
    Set.Subset.trans Algebra.subset_adjoin (show B ≤ M.A ⊔ B from le_sup_right)⟩

lemma exists_rep (x : k) :
    ∃ (N : ModelQ k), M ≤ N ∧ x ∈ N.A := by
  obtain ⟨N,e,h⟩ := M.exists_contains _ (Set.finite_singleton x)
  exact ⟨N,e,h rfl⟩

lemma exists_unit (x : M) (h : x ≠ 0) :
    ∃ (N : ModelQ k) (e : M ≤ N), IsUnit (into e x) := by
  obtain ⟨N,e,hN⟩ := M.exists_rep (M.inc x)⁻¹
  refine ⟨N,e,isUnit_iff_exists_inv.mpr ⟨⟨_,hN⟩,Subtype.ext ?_⟩⟩
  exact mul_inv_cancel₀ ((map_ne_zero_iff M.inc M.injective).mpr h)

lemma exists_of_fraction (R : Type) [CommRing R] [Algebra ℚ R] [Algebra.FiniteType ℚ R]
    [Algebra R k] [IsFractionRing R k] :
    ∃ (M : ModelQ k) (f : R →+* M), M.inc.comp f = algebraMap R k := by
  let f := (algebraMap R k).toRatAlgHom
  have ft : Algebra.FiniteType ℚ f.range :=
    Algebra.FiniteType.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have frac : IsFractionRing f.range k := by
    apply IsFractionRing.of_field
    intro z
    obtain ⟨x,y,_,e⟩ := IsFractionRing.div_surjective R z
    exact ⟨f.rangeRestrict x, f.rangeRestrict y, e.symm⟩
  exact ⟨⟨f.range⟩,f.rangeRestrict.toRingHom,rfl⟩

end ModelQ

end OAI.NumberTheory.Transcendence.PeriodRelations.Marked
