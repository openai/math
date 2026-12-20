module

public import OAI.RingTheory.Dimension.TranscendenceDegree
public import OAI.RingTheory.Dimension.ExtendedRank
public import Mathlib.RingTheory.Localization.Submodule

/-!
# Transcendence degree and finite generation

Algebraic independence over a domain persists in some prime quotient. This
reduces upper bounds for the transcendence degree to domains, even for
localizations and integral extensions of rings with zero divisors.

For field extensions, `Algebra.EssFiniteType` expresses finite generation.
We prove that intermediate fields inherit finite generation and characterize
finite generation of fraction fields by the rank over a polynomial subalgebra.
-/

@[expose] public section

noncomputable section

namespace OAI.RingTheory.Dimension

open Function Set

variable {k A B : Type*} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

/-! ### Prime quotients, localization and integral extension -/

section Quotient

variable [IsDomain k]

/-- Some prime quotient preserves the independence of the entire family. -/
theorem exists_prime_quotient_algebraicIndependent
    {ι : Type*} {x : ι → A} (hx : AlgebraicIndependent k x) :
    ∃ P : Ideal A, P.IsPrime ∧ AlgebraicIndependent k (Ideal.Quotient.mk P ∘ x) := by
  let f := MvPolynomial.aeval (R := k) x
  obtain ⟨P, -, hp, h⟩ := Ideal.exists_ideal_comap_le_prime ⊥ ⊥
    (Ideal.comap_bot_of_injective f hx).le
  refine ⟨P, hp, ?_⟩
  have hi : Injective ((Ideal.Quotient.mkₐ k P).comp f) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    apply h
    exact show f p ∈ P from Ideal.Quotient.eq_zero_iff_mem.mp hp
  unfold f at hi
  rw [MvPolynomial.comp_aeval] at hi
  exact hi

theorem enatTrdeg_le_of_prime_quotients {d : ℕ∞}
    (h : ∀ (P : Ideal A) [P.IsPrime], enatTrdeg k (A ⧸ P) ≤ d) : enatTrdeg k A ≤ d := by
  apply enatTrdeg_le_of_finite_independent
  intro n x hx
  obtain ⟨P, hp, hi⟩ := exists_prime_quotient_algebraicIndependent hx
  simpa using (card_le_enatTrdeg hi).trans (h P)

end Quotient

section Extension

variable (k A B) [IsDomain k] [Algebra A B] [IsScalarTower k A B]

/-- Localization cannot increase transcendence degree (even with zero-divisors). -/
theorem enatTrdeg_le_of_isLocalization (M : Submonoid A) [IsLocalization M B] :
    enatTrdeg k B ≤ enatTrdeg k A := by
  apply enatTrdeg_le_of_prime_quotients
  intro P hP
  let f := (Ideal.Quotient.mkₐ k P).comp (IsScalarTower.toAlgHom k A B)
  have : Algebra.IsAlgebraic f.range (B ⧸ P) := by
    constructor
    intro x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨⟨a, t⟩, e⟩ := IsLocalization.surj M b
    have u : IsUnit (f t) := (IsLocalization.map_units B t).map (Ideal.Quotient.mk P)
    have he : f t * Ideal.Quotient.mk P b = f a := by
      rw [mul_comm]
      exact (map_mul _ _ _).symm.trans (congrArg (Ideal.Quotient.mk P) e)
    have alg (a : A) : IsAlgebraic f.range (f a) :=
      isAlgebraic_algebraMap (f.rangeRestrict a)
    exact .of_mul (mem_nonZeroDivisors_of_ne_zero u.ne_zero) (alg _) (he.symm ▸ alg a)
  exact (enatTrdeg_eq_of_isAlgebraic k f.range _).trans_le (enatTrdeg_range_le f)

theorem enatTrdeg_le_of_isIntegral [Algebra.IsIntegral A B] : enatTrdeg k B ≤ enatTrdeg k A := by
  apply enatTrdeg_le_of_prime_quotients
  intro P hP
  let f := IsScalarTower.toAlgHom k A (B ⧸ P)
  let : Algebra A f.range := f.rangeRestrict.toAlgebra
  have : IsScalarTower A f.range (B ⧸ P) := .of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsIntegral f.range (B ⧸ P) := .tower_top A
  exact (enatTrdeg_eq_of_isAlgebraic k f.range _).trans_le (enatTrdeg_range_le f)

theorem enatTrdeg_eq_of_isIntegral [Algebra.IsIntegral A B] [FaithfulSMul A B] :
    enatTrdeg k B = enatTrdeg k A :=
  (enatTrdeg_le_of_isIntegral k A B).antisymm (enatTrdeg_le_of_faithfulSMul k A B)

end Extension

variable (k A) in
theorem enatTrdeg_lt_top [IsDomain k] [h : Algebra.EssFiniteType k A] : enatTrdeg k A < ⊤ := by
  obtain ⟨A₀, M, _, _⟩ := (Algebra.essFiniteType_iff_exists_subalgebra k A).mp h
  exact (enatTrdeg_le_of_isLocalization k A₀ A M).trans_lt
    (enatTrdeg_lt_top_iff.mpr trdeg_lt_aleph0_of_finiteType)

/-! ### Subextensions -/

section Subext

open scoped TensorProduct

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

private theorem mem_baseField_of_tmul_eq {x : K} (h : x ⊗ₜ[F] (1 : K) = (1 : K) ⊗ₜ[F] x) :
    x ∈ range (algebraMap F K) := by
  obtain ⟨f, hf⟩ := (Algebra.linearMap F K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap F K).injective)
  have hf1 : f 1 = 1 := by simpa using LinearMap.congr_fun hf 1
  refine ⟨f x, ?_⟩
  simpa only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hf1, map_one, one_mul,
    Algebra.smul_def, mul_one] using
    congrArg (fun z ↦ TensorProduct.lid F K (f.rTensor K z)) h

/-- Intermediate fields of a finitely generated extension are finitely generated.

In the noetherian self-tensor, imposing equality on the subfield is the same as imposing
equality on a finite list of elements of that subfield. Thus the field generated by that list
already contains the subfield, by the equalizer property for field extensions. -/
theorem essFiniteType_intermediateField [Algebra.EssFiniteType F K]
    (E : IntermediateField F K) : Algebra.EssFiniteType F E := by
  have : IsNoetherianRing (K ⊗[F] K) := Algebra.EssFiniteType.isNoetherianRing K _
  let d (x : K) := x ⊗ₜ[F] (1 : K) - (1 : K) ⊗ₜ[F] x
  obtain ⟨s, hs, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp
    (IsNoetherian.noetherian (Ideal.span (d '' E)))
  choose x hx hd using fun i : s ↦ hs i.2
  let L := IntermediateField.adjoin F (range x)
  let f := Algebra.TensorProduct.mapOfCompatibleSMul L F F K K
  have hf : Ideal.span (d '' E) ≤ RingHom.ker f := by
    rw [show Ideal.span (d '' E) = Ideal.span (s : Set _) from he, Ideal.span_le]
    rintro a ha
    let i : s := ⟨a, ha⟩
    change f i.val = 0
    rw [← hd i]
    simp only [d, f, map_sub, Algebra.TensorProduct.mapOfCompatibleSMul_tmul,
      sub_eq_zero]
    have hxL : x i ∈ L := IntermediateField.subset_adjoin _ _ (mem_range_self _)
    exact Algebra.TensorProduct.tmul_one_eq_one_tmul (⟨x i, hxL⟩ : L)
  rw [IntermediateField.essFiniteType_iff, IntermediateField.fg_def]
  refine ⟨range x, finite_range x, le_antisymm ?_ ?_⟩
  · exact IntermediateField.adjoin_le_iff.mpr (range_subset_iff.mpr hx)
  · intro y hy
    have hz : f (d y) = 0 := hf (Ideal.subset_span ⟨y, hy, rfl⟩)
    simp only [d, f, map_sub, Algebra.TensorProduct.mapOfCompatibleSMul_tmul,
      sub_eq_zero] at hz
    obtain ⟨z, rfl⟩ := mem_baseField_of_tmul_eq hz
    exact z.2

variable {E : Type*} [Field E] [Algebra F E] [Algebra.EssFiniteType F K]

theorem essFiniteType_of_field_embedding (f : E →ₐ[F] K) :
    Algebra.EssFiniteType F E :=
  (Algebra.EssFiniteType.iff_of_algEquiv f.equivFieldRange).mpr (essFiniteType_intermediateField _)

theorem finite_of_enatTrdeg_le [Algebra E K] [IsScalarTower F E K]
    (h : enatTrdeg F K ≤ enatTrdeg F E) : Module.Finite E K := by
  have hf := (enatTrdeg_le_of_faithfulSMul F E K).trans_lt (enatTrdeg_lt_top F K)
  have := Algebra.EssFiniteType.of_comp F E K
  have := isAlgebraic_of_enatTrdeg_le hf h
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

theorem finite_of_isTranscendenceBasis {ι : Type*} {x : ι → K}
    (hx : IsTranscendenceBasis F x) :
    Module.Finite (IntermediateField.adjoin F (range x)) K :=
  finite_of_enatTrdeg_le (F := F)
    ((enatTrdeg_eq_card hx).trans (enatTrdeg_fieldAdjoin_eq_card hx.1).symm).le

end Subext

/-! ### Base change and composita -/

section BaseChange

open scoped TensorProduct

variable (l : Type*) [CommRing l] [Algebra k l] [Algebra l B] [IsScalarTower k l B]

private theorem enatTrdeg_le_of_adjoin_eq_top_domain [Nontrivial k] [Nontrivial l]
    [FaithfulSMul k l] [IsDomain B] (f : A →ₐ[k] B) (h : Algebra.adjoin l (range f) = ⊤) :
    enatTrdeg l B ≤ enatTrdeg k A := by
  by_cases hj : Injective (algebraMap l B)
  · have := (faithfulSMul_iff_algebraMap_injective l B).mpr hj
    have : Algebra.IsAlgebraic (Algebra.adjoin l (range f)) B := by
      rw [h]
      exact ⟨fun b ↦ isAlgebraic_algebraMap (⟨b, trivial⟩ : (⊤ : Subalgebra l B))⟩
    obtain ⟨s, hs, hi⟩ := exists_isTranscendenceBasis_subset (R := l) (range f)
    choose x hx using fun i : s ↦ hs i.2
    have hix : AlgebraicIndependent k x := .of_comp f (by
      rw [show f ∘ x = Subtype.val from funext hx]
      exact hi.1.restrictScalars (FaithfulSMul.algebraMap_injective k l))
    exact (enatTrdeg_eq_card hi).trans_le (card_le_enatTrdeg hix)
  · rw [enatTrdeg_eq_zero_of_not_injective hj]
    exact bot_le

theorem enatTrdeg_le_of_adjoin_eq_top [Nontrivial k] [IsDomain l] [FaithfulSMul k l]
    (f : A →ₐ[k] B) (h : Algebra.adjoin l (range f) = ⊤) : enatTrdeg l B ≤ enatTrdeg k A := by
  apply enatTrdeg_le_of_prime_quotients
  intro P hp
  apply enatTrdeg_le_of_adjoin_eq_top_domain l ((Ideal.Quotient.mkₐ k P).comp f)
  change Algebra.adjoin l (range ((Ideal.Quotient.mkₐ l P) ∘ f)) = ⊤
  rw [range_comp, Algebra.adjoin_image, h, Algebra.map_top, AlgHom.range_eq_top]
  exact Ideal.Quotient.mkₐ_surjective _ _

variable (k A) in
theorem enatTrdeg_baseChange_le [Nontrivial k] [IsDomain l] [FaithfulSMul k l] :
    enatTrdeg l (l ⊗[k] A) ≤ enatTrdeg k A := by
  apply enatTrdeg_le_of_adjoin_eq_top l Algebra.TensorProduct.includeRight
  rw [← image_univ]
  exact Algebra.TensorProduct.adjoin_one_tmul_image_eq_top _ (Algebra.adjoin_univ k A)

private theorem exists_range_eq_adjoin (f : A →ₐ[k] B) :
    ∃ g : l ⊗[k] A →ₐ[l] B, Algebra.adjoin l (range f) = g.range := by
  let g : l ⊗[k] A →ₐ[l] B :=
    Algebra.TensorProduct.lift (Algebra.ofId l B) f (fun _ _ ↦ Commute.all ..)
  refine ⟨g, ?_⟩
  have e : range f = g '' ((fun x ↦ 1 ⊗ₜ[k] x) '' univ) := by
    simp [image_image, g]
  rw [e, Algebra.adjoin_image, Algebra.TensorProduct.adjoin_one_tmul_image_eq_top _
    (Algebra.adjoin_univ k A), Algebra.map_top]

theorem enatTrdeg_adjoin_range_algHom_le [Nontrivial k] [IsDomain l] [FaithfulSMul k l]
    (f : A →ₐ[k] B) : enatTrdeg l (Algebra.adjoin l (range f)) ≤ enatTrdeg k A := by
  obtain ⟨g, hg⟩ := exists_range_eq_adjoin l f
  rw [hg]
  exact (enatTrdeg_range_le g).trans (enatTrdeg_baseChange_le k A l)

theorem essFiniteType_adjoin_range [Algebra.EssFiniteType k A]
    (f : A →ₐ[k] B) : Algebra.EssFiniteType l (Algebra.adjoin l (range f)) := by
  obtain ⟨g, hg⟩ := exists_range_eq_adjoin l f
  rw [hg]
  exact .of_surjective g.rangeRestrict g.rangeRestrict_surjective

end BaseChange

variable (F : Type*) {L : Type*} [Field F] [Field L] [Algebra k F] [Algebra F L] [Algebra k L]
  [IsScalarTower k F L]

theorem enatTrdeg_fieldAdjoin_range_algHom_le [Nontrivial k] [FaithfulSMul k F]
    (f : A →ₐ[k] L) : enatTrdeg F (IntermediateField.adjoin F (range f)) ≤ enatTrdeg k A :=
  (enatTrdeg_fieldAdjoin F _).trans_le (enatTrdeg_adjoin_range_algHom_le F f)

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem essFiniteType_fieldAdjoin_range [Algebra.EssFiniteType k A]
    (f : A →ₐ[k] L) : Algebra.EssFiniteType F (IntermediateField.adjoin F (range f)) := by
  have := essFiniteType_adjoin_range F f
  have := Algebra.EssFiniteType.of_isLocalization (IntermediateField.adjoin F (range f))
    (nonZeroDivisors (Algebra.adjoin F (range f)))
  exact .comp _ (Algebra.adjoin F (range f)) _

/-! ### Finite generation of fraction fields -/

section
variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
  [FaithfulSMul R S] [IsDomain S]

attribute [local instance] FractionRing.liftAlgebra

/-- In an algebraic extension of domains, finite generic rank is equivalent to the
fraction field being essentially of finite type over the base. -/
lemma essFiniteType_fractionRing_iff [Algebra.IsAlgebraic R S] :
    Algebra.EssFiniteType R (FractionRing S) ↔ enatRank R S < ⊤ := by
  have := IsDomain.of_faithfulSMul R S
  have := Algebra.EssFiniteType.of_isLocalization (FractionRing R) (nonZeroDivisors R)
  have := Algebra.IsPushout.isAlgebraic R S (FractionRing R) (FractionRing S)
  rw [Algebra.EssFiniteType.comp_iff R (FractionRing R), enatRank,
    ← Algebra.IsAlgebraic.rank_fractionRing, ← enatRank_def, enatRank_lt_top_iff]
  exact ⟨fun _ => Algebra.finite_of_essFiniteType_of_isAlgebraic, fun _ => inferInstance⟩

lemma essFiniteType_fractionRing_iff_of_tower
    (k : Type*) [CommRing k] [Algebra k R] [Algebra k S] [IsScalarTower k R S]
    [Algebra.EssFiniteType k R] [Algebra.IsAlgebraic R S] :
    Algebra.EssFiniteType k (FractionRing S) ↔ enatRank R S < ⊤ := by
  have : IsScalarTower k R (FractionRing S) := IsScalarTower.to₁₂₄ k R S _
  rw [Algebra.EssFiniteType.comp_iff k R, essFiniteType_fractionRing_iff]

variable {R S} in
/-- For a finite transcendence basis, finite generation of the fraction field is
equivalent to finite rank over the polynomial algebra on that basis. -/
lemma essFiniteType_fractionRing_iff_of_isTranscendenceBasis
    {ι : Type*} [Finite ι] {x : ι → S} (h : IsTranscendenceBasis R x) :
    Algebra.EssFiniteType R (FractionRing S) ↔ enatRank (Algebra.adjoin R (range x)) S < ⊤ := by
  have := IsDomain.of_faithfulSMul R S
  have := h.isAlgebraic
  have : Algebra.FiniteType R (Algebra.adjoin R (range x)) :=
    (Subalgebra.fg_iff_finiteType _).mp (Subalgebra.fg_def.mpr ⟨_, finite_range x, rfl⟩)
  exact essFiniteType_fractionRing_iff_of_tower _ _ _

end

end OAI.RingTheory.Dimension
