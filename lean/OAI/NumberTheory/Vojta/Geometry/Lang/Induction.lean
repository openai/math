module

public import OAI.NumberTheory.Vojta.Geometry.Lang.IntegralSections
public import OAI.NumberTheory.Vojta.Geometry.Lang.FinitenessCriterion
public import OAI.NumberTheory.Vojta.Geometry.Exceptional.Properties
public import OAI.NumberTheory.Vojta.Geometry.Marking.TotalSpace
import OAI.NumberTheory.Vojta.Geometry.Lang.IntegralFiniteness
import OAI.NumberTheory.Vojta.Geometry.Lang.Specialization
import OAI.NumberTheory.Vojta.Geometry.Scheme.GeometricIntegrality
import OAI.NumberTheory.Transcendence.Geo.Resolution.Main
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Scheme.Normalize
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-!
# Theorem C: induction

Here we construct the auxiliary curve for the transcendence-degree
induction, and prove `integralFiniteness_of_numberFields`: Theorem C follows from

* geometric exceptional locus properties;
* marking the total space;
* the number field case of finiteness.

These inputs are proved separately.
-/

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry.Lang

variable {k K : Type} [Field k] [Field K]

/-! ### The auxiliary curve -/

private lemma curve_dim {C : Scheme.{0}} [IsIntegral C]
    (c : C ⟶ Sp k) [Smooth c]
    [Algebra k K] (tr : Algebra.trdeg k K = 1)
    {η : Sp K ⟶ C} (hη : IsGenericInclusion η)
    (e : η ≫ c = Sp.map (algebraMap k K)) :
    SmoothOfRelativeDimension 1 c := by
  have := hη.isPreimmersion
  let x : Sp K := IsLocalRing.closedPoint K
  have ht : c.resTrdeg (η x) = 1 := by
    rw [← Scheme.Hom.resTrdeg_comp_of_isPreimmersion, e, Scheme.Hom.resTrdeg,
      Sp.map_pt, Sp.toRingHom_pt, RingHom.trdegENat_comp_field,
      RingHom.trdegENat_of_surjective (Scheme.pt.surjective_toRingHom_ptRes x),
      RingHom.trdegENat_algebraMap, tr, add_zero]
    exact map_one _
  have hr : c.rdim (η x) = 1 := by
    apply Nat.cast_injective (R := ℕ∞)
    have hm : IsMax (genericPoint C) := fun {z} _ => genericPoint_specializes z
    rw [(c.smoothAt _).rdim_eq_resTrdeg_add_coheight, ht, hη.apply_eq,
      Order.coheight_eq_zero.mpr hm, add_zero, Nat.cast_one]
  refine Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨inferInstance, fun y => ?_⟩
  rw [← hr]
  exact_mod_cast (c.rdim_eq_dim y).trans (c.rdim_eq_dim _).symm

variable [CharZero k]

open OAI.NumberTheory.Transcendence in
private lemma model [Algebra k K] [Algebra.EssFiniteType k K] :
    ∃ (C : Scheme.{0}) (c : C ⟶ Sp k) (η : Sp K ⟶ C),
      IsProjective c ∧ Smooth c ∧ IsDominant η ∧ Mono η ∧
        η ≫ c = Sp.map (algebraMap k K) := by
  obtain ⟨R, _, _⟩ := finite_subalg k K
  let p := Sp.map (algebraMap k R)
  let a := Sp.map (algebraMap R K)
  have : LocallyOfFiniteType p :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : LocallyOfFinitePresentation p :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr ‹_›
  have : IsPreimmersion a := .of_isLocalization (nonZeroDivisors R)
  have : IsSchemeTheoreticallyDominant a :=
    dense_specMap _ (IsFractionRing.injective R K)
  obtain ⟨x, hx⟩ := a.denseRange.exists_mem_open p.smoothLocus.isOpen
    p.dense_smoothLocus_of_perfectField.nonempty
  obtain ⟨_, ⟨U : (Sp R).Opens, hU, rfl⟩, hxU, sub⟩ :=
    (Sp R).isBasis_affineOpens.exists_subset_of_mem_open hx p.smoothLocus.isOpen
  have : IsAffine U.toScheme := hU
  have hs : Smooth (U.ι ≫ p) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq U.ι p]
    exact top_unique fun y _ => sub y.property
  let b := IsOpenImmersion.lift U.ι a (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x])
  have e : b ≫ U.ι = a := IsOpenImmersion.lift_fac ..
  have : Mono b := mono_of_mono_fac e
  have : IsDominant (b ≫ U.ι) := by rw [e]; infer_instance
  have := IsDominant.of_comp_of_isOpenImmersion b U.ι
  have := Resolution.assemblyStep
  obtain ⟨M, proj, -⟩ := Resolution.compactifyAffine _ hs
  have : IsDominant M.j := ⟨M.dense⟩
  refine ⟨M.Y, M.π, b ≫ M.j, proj, inferInstance, inferInstance, inferInstance, ?_⟩
  rw [Category.assoc, M.over, ← Category.assoc, e]
  unfold a p
  rw [← Sp.map_comp, ← IsScalarTower.algebraMap_eq]

private lemma auxiliary_curve [Algebra k K] [Algebra.EssFiniteType k K]
    (tr : Algebra.trdeg k K = 1)
    (constants : ∀ x : K, IsAlgebraic k x → ∃ y, algebraMap k K y = x) :
    ∃ (C : Scheme.{0}) (_ : IsIntegral C) (c : C ⟶ Sp k),
      IsProjective c ∧ GeometricallyIntegral c ∧ SmoothOfRelativeDimension 1 c ∧
        ∃ η : Sp K ⟶ C, IsGenericInclusion η := by
  obtain ⟨C, c, η, proj, _, _, _, e⟩ := model (k := k) (K := K)
  have := Smooth.isReduced c
  have : QuasiCompact η := ⟨fun _ _ _ => (Set.toFinite _).isCompact⟩
  have geom : GeometricallyIntegral c :=
    geom_integral_of_dominant c η (by rw [e]; exact geom_integral_of_regular constants)
  have := GeometricallyIntegral.isIntegral_of_subsingleton c
  have hη := IsGenericInclusion.of_isDominant η
  exact ⟨C, ‹_›, c, proj, geom, curve_dim c tr hη e, η, hη⟩

/-! ### Choosing a field of constants -/

open Cardinal

section
omit [CharZero k]
variable [Algebra k K]

open scoped IntermediateField.algebraAdjoinAdjoin in
private lemma coordinates {n : ℕ} (h : (n : Cardinal) ≤ Algebra.trdeg k K) :
    ∃ E : IntermediateField k K, Algebra.trdeg k E = n := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k K
  have le : Cardinal.mk (Fin n) ≤ Cardinal.mk s := by
    rwa [hs.cardinalMk_eq_trdeg, mk_fin]
  obtain ⟨i⟩ := le
  let x : Fin n → K := Subtype.val ∘ i
  have hx : AlgebraicIndependent k x := hs.1.comp i i.injective
  refine ⟨IntermediateField.adjoin k (Set.range x), ?_⟩
  rw [← trdeg_add_eq k (Algebra.adjoin k (Set.range x)),
    trdeg_eq_zero (R := (Algebra.adjoin k (Set.range x))), add_zero,
    ← hx.aevalEquiv.trdeg_eq, MvPolynomial.trdeg_of_isDomain]
  simp

private lemma constants_one (h : Algebra.trdeg k K = 1) :
    ∃ E : IntermediateField k K, Algebra.trdeg E K = 1 ∧
      ∀ x : K, IsAlgebraic E x → ∃ y, algebraMap E K y = x := by
  rw [← trdeg_add_eq k (algebraicClosure k K), trdeg_eq_zero, zero_add] at h
  refine ⟨_, h, ?_⟩
  intro x hx
  have hm := mem_algebraicClosure_iff.mpr hx
  rw [algebraicClosure.algebraicClosure_eq_bot] at hm
  exact IntermediateField.mem_bot.mp hm

private lemma constants {n : ℕ} (h : Algebra.trdeg k K = n + 1) :
    ∃ E : IntermediateField k K, Algebra.trdeg E K = 1 ∧
      ∀ x : K, IsAlgebraic E x → ∃ y, algebraMap E K y = x := by
  have le : (n : Cardinal) ≤ Algebra.trdeg k K := h.ge.trans' le_self_add
  obtain ⟨F, hF⟩ := coordinates le
  have tr : Algebra.trdeg F K = 1 := by
    rw [← add_nat_inj n, add_comm 1, ← h, add_comm, ← hF, trdeg_add_eq k F]
  obtain ⟨E, hE⟩ := constants_one tr
  exact ⟨E.restrictScalars k, hE⟩

end

/-! ### Induction and conclusion -/

variable [CharZero K] [Algebra.EssFiniteType ℚ K]
  (exc : ExceptionalLocusTheorem) (mark : TotalSpaceMarking)

include exc mark in
private lemma apply_induction {n : ℕ}
    (ih : ∀ (L : Type) [Field L] [CharZero L] [Algebra.EssFiniteType ℚ L],
      Algebra.trdeg ℚ L = n → Finiteness L)
    (h : Algebra.trdeg ℚ K = n + 1)
    [Algebra ℚ k] [fg : Algebra.EssFiniteType ℚ k] [Algebra k K]
    (tr : Algebra.trdeg k K = 1)
    (const : ∀ x : K, IsAlgebraic k x → ∃ y, algebraMap k K y = x) :
    ¬ Problem K := by
  have := Algebra.EssFiniteType.of_comp ℚ k K
  obtain ⟨C, _, c, _, _, _, η, hη⟩ := auxiliary_curve tr const
  have : Algebra.EssFiniteType ℤ ℚ := .of_isLocalization ℚ (nonZeroDivisors ℤ)
  have := Algebra.EssFiniteType.comp ℤ ℚ k
  apply specialize_step c exc mark hη
  intro L _ _ _
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have := Algebra.EssFiniteType.comp ℚ k L
  apply ih
  rw [← trdeg_add_eq ℚ k, trdeg_eq_zero (R := k), add_zero,
    ← add_one_inj, ← h, ← tr, trdeg_add_eq ℚ k]

omit [Algebra.EssFiniteType ℚ K] in
private lemma enough_curve (h : ¬ Problem K) : Finiteness K :=
  reduce_to_nondensity (fun q _ => geom_integral_of_dense q) h

include exc mark in
private lemma induct (nf : NumberFieldFiniteness) (n : ℕ) (h : Algebra.trdeg ℚ K = n) :
    Finiteness K := by
  induction n generalizing K with
  | zero =>
    rw [Nat.cast_zero, trdeg_eq_zero_iff] at h
    have : FiniteDimensional ℚ K := Algebra.finite_of_essFiniteType_of_isAlgebraic
    have : NumberField K := {}
    exact @enough_curve K _ _ (number_field (K := K) nf)
  | succ n ih =>
    rw [Nat.cast_succ] at h
    obtain ⟨E, tr, const⟩ := constants h
    have := IntermediateField.essFiniteType_iff.mpr E.fg_of_essFiniteType
    exact @enough_curve K _ _ (apply_induction (fg := this) exc mark (fun _ _ _ _ => ih) h tr const)

private lemma tr_finite : Algebra.trdeg ℚ K < aleph0 := by
  obtain ⟨R, _, _⟩ := finite_subalg ℚ K
  have := IsLocalization.isAlgebraic K (nonZeroDivisors R)
  rw [← trdeg_add_eq ℚ R, trdeg_eq_zero (R := R), add_zero]
  exact trdeg_lt_aleph0_of_finiteType

include exc mark in
public theorem integralFiniteness_of_numberFields (nf : NumberFieldFiniteness) : IntegralFinitenessTheorem := by
  refine integralPointFiniteness exc ?_
  intro L _ _ _
  obtain ⟨n, h⟩ := Cardinal.lt_aleph0.mp (tr_finite (K := L))
  exact @induct L _ _ _ exc mark nf n h

end OAI.NumberTheory.Vojta.Geometry.Lang
