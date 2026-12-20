module

public import Mathlib.SetTheory.Cardinal.ENat
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Transcendence degree with values in `ℕ∞`

Passing from cardinals to extended naturals lets us compare transcendence degrees
in different universes without cardinal lifts. The degree adds along injective
towers of domains and is unchanged by passage to the fraction field.

* `natCast_le_enatTrdeg_iff` tests a finite lower bound by independent families.
* `enatTrdeg_eq_card` computes the degree from a transcendence basis.
* `injective_of_enatTrdeg_range` detects injectivity for maps from domains of
  finite transcendence degree.
-/

@[expose] public section

noncomputable section

namespace OAI.RingTheory.Dimension

open Cardinal Function Set

/-- The transcendence degree of `A` over `k`, with every infinite degree represented by `⊤`. -/
def enatTrdeg (k A : Type*) [CommRing k] [CommRing A] [Algebra k A] : ℕ∞ :=
  Cardinal.toENat (Algebra.trdeg k A)

/-! ### Algebra maps and subalgebras -/

variable {k A B : Type*} [CommRing k] [CommRing A] [CommRing B]
variable [Algebra k A] [Algebra k B]
variable {ι : Type*} {x : ι → A}

theorem enatTrdeg_lt_top_iff : enatTrdeg k A < ⊤ ↔ Algebra.trdeg k A < ℵ₀ :=
  toENat_lt_top

theorem enatTrdeg_eq_natCast_iff_trdeg {n : ℕ} : enatTrdeg k A = n ↔ Algebra.trdeg k A = n :=
  toENat_eq_natCast

theorem enatTrdeg_eq_zero_iff : enatTrdeg k A = 0 ↔ Algebra.IsAlgebraic k A :=
  toENat_eq_zero.trans trdeg_eq_zero_iff

variable (k A) in
theorem enatTrdeg_eq_zero [Algebra.IsAlgebraic k A] : enatTrdeg k A = 0 :=
  enatTrdeg_eq_zero_iff.mpr inferInstance

theorem enatTrdeg_eq_zero_of_not_injective (h : ¬ Injective (algebraMap k A)) :
    enatTrdeg k A = 0 :=
  toENat_eq_zero.mpr (trdeg_eq_zero_of_not_injective h)

theorem enatTrdeg_le_of_injective (f : A →ₐ[k] B) (hf : Injective f) :
    enatTrdeg k A ≤ enatTrdeg k B := by
  simpa only [enatTrdeg, toENat_lift] using enat_gc.monotone_u (lift_trdeg_le_of_injective f hf)

theorem enatTrdeg_le_of_surjective (f : A →ₐ[k] B) (hf : Surjective f) :
    enatTrdeg k B ≤ enatTrdeg k A := by
  simpa only [enatTrdeg, toENat_lift] using enat_gc.monotone_u (lift_trdeg_le_of_surjective f hf)

theorem enatTrdeg_eq_of_algEquiv (e : A ≃ₐ[k] B) : enatTrdeg k A = enatTrdeg k B := by
  simpa only [enatTrdeg, toENat_lift] using congrArg toENat e.lift_trdeg_eq

variable (k A B) in
theorem enatTrdeg_le_of_faithfulSMul [Algebra A B] [IsScalarTower k A B] [FaithfulSMul A B] :
    enatTrdeg k A ≤ enatTrdeg k B :=
  enatTrdeg_le_of_injective (IsScalarTower.toAlgHom k A B) (FaithfulSMul.algebraMap_injective A B)

variable (k) in
theorem enatTrdeg_quotient_le (I : Ideal A) : enatTrdeg k (A ⧸ I) ≤ enatTrdeg k A :=
  enatTrdeg_le_of_surjective (Ideal.Quotient.mkₐ k I) (Ideal.Quotient.mkₐ_surjective k I)

theorem enatTrdeg_subalgebra_le (S : Subalgebra k A) : enatTrdeg k S ≤ enatTrdeg k A :=
  enatTrdeg_le_of_injective S.val Subtype.val_injective

theorem enatTrdeg_subalgebra_mono {S T : Subalgebra k A} (h : S ≤ T) :
    enatTrdeg k S ≤ enatTrdeg k T :=
  enatTrdeg_le_of_injective (Subalgebra.inclusion h) (Subalgebra.inclusion_injective h)

theorem enatTrdeg_range_le (f : A →ₐ[k] B) : enatTrdeg k f.range ≤ enatTrdeg k A :=
  enatTrdeg_le_of_surjective f.rangeRestrict f.rangeRestrict_surjective

section Intermediate
variable {F E : Type*} [Field F] [Field E] [Algebra F E]

theorem enatTrdeg_intermediateField_le (S : IntermediateField F E) :
    enatTrdeg F S ≤ enatTrdeg F E :=
  enatTrdeg_le_of_injective S.val S.val.injective

theorem enatTrdeg_intermediateField_mono {S T : IntermediateField F E} (h : S ≤ T) :
    enatTrdeg F S ≤ enatTrdeg F T :=
  enatTrdeg_le_of_injective (IntermediateField.inclusion h)
    (IntermediateField.inclusion h).injective

end Intermediate

/-! ### Towers -/

section Tower

variable (k A B) [Nontrivial k] [Algebra A B] [IsScalarTower k A B]

/-- Transcendence degrees add along an injective tower of domains. -/
theorem enatTrdeg_add_eq [NoZeroDivisors B] [FaithfulSMul k A] [FaithfulSMul A B] :
    enatTrdeg k A + enatTrdeg A B = enatTrdeg k B := by
  simpa only [enatTrdeg, map_add, toENat_lift] using congrArg toENat (lift_trdeg_add_eq k A B)

theorem enatTrdeg_add_le [FaithfulSMul k A] [FaithfulSMul A B] :
    enatTrdeg k A + enatTrdeg A B ≤ enatTrdeg k B := by
  simpa only [enatTrdeg, map_add, toENat_lift] using
    enat_gc.monotone_u (lift_trdeg_add_le (R := k) (S := A) (A := B))

theorem enatTrdeg_tower_right_le [FaithfulSMul k A] : enatTrdeg A B ≤ enatTrdeg k B := by
  by_cases h : Injective (algebraMap A B)
  · have := (faithfulSMul_iff_algebraMap_injective A B).mpr h
    exact le_add_self.trans (enatTrdeg_add_le k A B)
  · rw [enatTrdeg_eq_zero_of_not_injective h]
    exact bot_le

theorem enatTrdeg_eq_of_isAlgebraic [NoZeroDivisors B] [FaithfulSMul A B]
    [Algebra.IsAlgebraic A B] :
    enatTrdeg k B = enatTrdeg k A := by
  by_cases h : Injective (algebraMap k A)
  · have := (faithfulSMul_iff_algebraMap_injective k A).mpr h
    rw [← enatTrdeg_add_eq k A B, enatTrdeg_eq_zero A B, add_zero]
  · rw [enatTrdeg_eq_zero_of_not_injective h]
    apply enatTrdeg_eq_zero_of_not_injective
    rw [IsScalarTower.algebraMap_eq k A B]
    exact fun h' ↦ h (Function.Injective.of_comp h')

theorem enatTrdeg_eq_of_isAlgebraic_left [NoZeroDivisors B] [FaithfulSMul k A]
    [FaithfulSMul A B] [Algebra.IsAlgebraic k A] : enatTrdeg k B = enatTrdeg A B := by
  rw [← enatTrdeg_add_eq k A B, enatTrdeg_eq_zero k A, zero_add]

variable {k A B} in
theorem isAlgebraic_of_enatTrdeg_le [FaithfulSMul k A] (fin : enatTrdeg k A < ⊤)
    (h : enatTrdeg k B ≤ enatTrdeg k A) : Algebra.IsAlgebraic A B := by
  by_cases hj : Injective (algebraMap A B)
  · have := (faithfulSMul_iff_algebraMap_injective A B).mpr hj
    rw [← enatTrdeg_eq_zero_iff]
    refine le_antisymm ?_ bot_le
    rw [← ENat.add_le_add_iff_left fin.ne, add_zero]
    exact (enatTrdeg_add_le k A B).trans h
  · exact Algebra.isAlgebraic_of_not_injective hj

theorem enatTrdeg_of_isLocalization [IsDomain A]
    (M : Submonoid A) [IsLocalization M B] (h : M ≤ nonZeroDivisors A) :
    enatTrdeg k B = enatTrdeg k A := by
  have := IsLocalization.isDomain_of_le_nonZeroDivisors B h
  have := IsLocalization.isAlgebraic B M
  have := (faithfulSMul_iff_algebraMap_injective A B).mpr (IsLocalization.injective B h)
  exact enatTrdeg_eq_of_isAlgebraic k A B

theorem enatTrdeg_of_isFractionRing [IsDomain A] [IsFractionRing A B] :
    enatTrdeg k B = enatTrdeg k A :=
  enatTrdeg_of_isLocalization k A B _ le_rfl

theorem enatTrdeg_fractionRing [IsDomain A] : enatTrdeg k (FractionRing A) = enatTrdeg k A :=
  enatTrdeg_of_isFractionRing k A _

end Tower

/-! ### Independent sets and transcendence bases -/

section Bases

variable [Nontrivial k]

theorem card_le_enatTrdeg (hx : AlgebraicIndependent k x) :
    ENat.card ι ≤ enatTrdeg k A := by
  simpa only [ENat.card, enatTrdeg, toENat_lift] using
    enat_gc.monotone_u hx.lift_cardinalMk_le_trdeg

theorem finite_of_enatTrdeg_lt_top (hx : AlgebraicIndependent k x)
    (fin : enatTrdeg k A < ⊤) : Finite ι :=
  ENat.card_lt_top.mp ((card_le_enatTrdeg hx).trans_lt fin)

theorem enatTrdeg_eq_card [NoZeroDivisors A]
    (hx : IsTranscendenceBasis k x) : enatTrdeg k A = ENat.card ι := by
  simpa only [ENat.card, enatTrdeg, toENat_lift] using
    congrArg toENat hx.lift_cardinalMk_eq_trdeg.symm

theorem natCast_le_enatTrdeg_iff [FaithfulSMul k A] {n : ℕ} :
    ↑n ≤ enatTrdeg k A ↔ ∃ x : Fin n → A, AlgebraicIndependent k x := by
  refine ⟨fun h ↦ ?_, fun ⟨x, hx⟩ ↦ by simpa using card_le_enatTrdeg hx⟩
  cases n with
  | zero =>
    exact ⟨Fin.elim0, algebraicIndependent_empty_type_iff.mpr
      (FaithfulSMul.algebraMap_injective k A)⟩
  | succ n =>
    rw [enatTrdeg, natCast_le_toENat, Nat.cast_succ, natCast_add_one_le_iff, Algebra.trdeg] at h
    obtain ⟨⟨s, hs⟩, h⟩ := exists_lt_of_lt_ciSup h
    obtain ⟨f⟩ : Nonempty (Fin (n + 1) ↪ s) := lift_mk_le'.mp (by
      rw [mk_fin, lift_natCast, lift_uzero, Nat.cast_add, Nat.cast_one, natCast_add_one_le_iff]
      exact h)
    exact ⟨_, AlgebraicIndependent.comp hs f f.injective⟩

/-- Bound `enatTrdeg` by testing finite independent families. -/
theorem enatTrdeg_le_of_finite_independent {d : ℕ∞}
    (h : ∀ (n : ℕ) (x : Fin n → A), AlgebraicIndependent k x → ↑n ≤ d) : enatTrdeg k A ≤ d := by
  by_cases hi : Injective (algebraMap k A)
  · have := (faithfulSMul_iff_algebraMap_injective k A).mpr hi
    refine ENat.forall_natCast_le_iff_le.mp fun n hn ↦ ?_
    obtain ⟨x, hx⟩ := natCast_le_enatTrdeg_iff.mp hn
    exact h n x hx
  · rw [enatTrdeg_eq_zero_of_not_injective hi]
    exact bot_le

theorem isTranscendenceBasis_of_enatTrdeg_le [Finite ι]
    (hx : AlgebraicIndependent k x) (h : enatTrdeg k A ≤ ENat.card ι) :
    IsTranscendenceBasis k x := by
  rw [hx.isTranscendenceBasis_iff_isAlgebraic]
  refine ⟨fun a ↦ of_not_not fun ha ↦ ?_⟩
  have hy := (hx.option_iff_transcendental a).mpr ha
  have := Fintype.ofFinite ι
  have hc := (card_le_enatTrdeg hy).trans h
  simp only [ENat.card_eq_coe_fintype_card, Nat.cast_le, Fintype.card_option] at hc
  exact Nat.not_succ_le_self _ hc

/-- A finite transcendence degree is attained by an independent family. The converse
assumes a domain in `enatTrdeg_eq_natCast_iff_exists_basis`, since maximal independent families
need not have maximum cardinality in general. -/
theorem exists_isTranscendenceBasis_fin [FaithfulSMul k A] {n : ℕ} (h : enatTrdeg k A = n) :
    ∃ x : Fin n → A, IsTranscendenceBasis k x := by
  obtain ⟨x, hx⟩ := natCast_le_enatTrdeg_iff.mp h.ge
  exact ⟨x, isTranscendenceBasis_of_enatTrdeg_le hx (by simp [h])⟩

theorem enatTrdeg_eq_natCast_iff_exists_basis [FaithfulSMul k A] [NoZeroDivisors A] {n : ℕ} :
    enatTrdeg k A = n ↔ ∃ x : Fin n → A, IsTranscendenceBasis k x := by
  refine ⟨exists_isTranscendenceBasis_fin, ?_⟩
  rintro ⟨x, hx⟩
  simpa using enatTrdeg_eq_card hx

end Bases

/-! ### Polynomial algebras and adjunction -/

section Adjoin

variable (k x) [IsDomain k]

variable (ι) in
theorem enatTrdeg_mvPolynomial : enatTrdeg k (MvPolynomial ι k) = ENat.card ι :=
  enatTrdeg_eq_card (IsTranscendenceBasis.mvPolynomial ι k)

theorem enatTrdeg_polynomial : enatTrdeg k (Polynomial k) = 1 := by simp [enatTrdeg]

theorem enatTrdeg_adjoin_range_le : enatTrdeg k (Algebra.adjoin k (range x)) ≤ ENat.card ι := by
  rw [Algebra.adjoin_range_eq_range_aeval, ← enatTrdeg_mvPolynomial k ι]
  exact enatTrdeg_range_le _

theorem enatTrdeg_adjoin_le (s : Set A) : enatTrdeg k (Algebra.adjoin k s) ≤ ENat.card s := by
  conv_lhs => rw [← Subtype.range_val (s := s)]
  exact enatTrdeg_adjoin_range_le k _

variable {k x} in
theorem enatTrdeg_adjoin_eq_card (hx : AlgebraicIndependent k x) :
    enatTrdeg k (Algebra.adjoin k (range x)) = ENat.card ι :=
  (enatTrdeg_eq_of_algEquiv hx.aevalEquiv.symm).trans (enatTrdeg_mvPolynomial k ι)

end Adjoin

/-- Spanning by exactly as many elements as the transcendence degree. -/
theorem isTranscendenceBasis_of_le_enatTrdeg [NoZeroDivisors A] [FaithfulSMul k A] [Finite ι]
    (alg : Algebra.IsAlgebraic (Algebra.adjoin k (range x)) A)
    (h : ENat.card ι ≤ enatTrdeg k A) : IsTranscendenceBasis k x := by
  apply Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite
  rw [← toENat_le_iff_of_le_aleph0 ((show lift #ι < ℵ₀ from by simp).le),
    toENat_lift, toENat_lift]
  exact h

section FieldAdjoin

open scoped IntermediateField.algebraAdjoinAdjoin
variable (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]

theorem enatTrdeg_fieldAdjoin (s : Set E) :
    enatTrdeg F (IntermediateField.adjoin F s) = enatTrdeg F (Algebra.adjoin F s) :=
  enatTrdeg_of_isFractionRing ..

theorem enatTrdeg_fieldAdjoin_le (s : Set E) :
    enatTrdeg F (IntermediateField.adjoin F s) ≤ ENat.card s :=
  (enatTrdeg_fieldAdjoin F s).trans_le (enatTrdeg_adjoin_le F s)

theorem enatTrdeg_fieldAdjoin_range_le (x : ι → E) :
    enatTrdeg F (IntermediateField.adjoin F (range x)) ≤ ENat.card ι :=
  (enatTrdeg_fieldAdjoin F _).trans_le (enatTrdeg_adjoin_range_le F x)

theorem isAlgebraic_adjoin_iff_fieldAdjoin (s : Set E) :
    Algebra.IsAlgebraic (Algebra.adjoin F s) E ↔
      Algebra.IsAlgebraic (IntermediateField.adjoin F s) E :=
  ⟨fun _ ↦ .extendScalars
      (FaithfulSMul.algebraMap_injective (Algebra.adjoin F s) (IntermediateField.adjoin F s)),
    fun _ ↦ .trans _ (IntermediateField.adjoin F s) _⟩

variable {F} in
theorem isAlgebraic_adjoin_of_fieldAdjoin_eq_top {s : Set E}
    (h : IntermediateField.adjoin F s = ⊤) : Algebra.IsAlgebraic (Algebra.adjoin F s) E := by
  rw [isAlgebraic_adjoin_iff_fieldAdjoin, h]
  refine ⟨fun x ↦ ?_⟩
  exact isAlgebraic_algebraMap (⟨x, trivial⟩ : (⊤ : IntermediateField F E))

variable {F} in
theorem enatTrdeg_fieldAdjoin_eq_card {x : ι → E}
    (hx : AlgebraicIndependent F x) :
    enatTrdeg F (IntermediateField.adjoin F (range x)) = ENat.card ι :=
  (enatTrdeg_fieldAdjoin F _).trans (enatTrdeg_adjoin_eq_card hx)

end FieldAdjoin

/-! ### Injectivity via transcendence degree -/

section

variable [Nontrivial k] [NoZeroDivisors A]

/-- If a transcendence basis stays independent under a hom from a domain, the hom is injective.
Indeed, injectivity on the polynomial subalgebra suffices by algebraicity. -/
theorem injective_of_isTranscendenceBasis
    (hx : IsTranscendenceBasis k x) (f : A →ₐ[k] B)
    (h : AlgebraicIndependent k (f ∘ x)) : Injective f := by
  let R := Algebra.adjoin k (range x)
  have : Algebra.IsAlgebraic R A := hx.isAlgebraic
  let : Algebra A B := f.toAlgebra
  suffices hi : Injective (algebraMap R B) from Algebra.IsAlgebraic.injective_tower_top A hi
  have hj : Injective (f.comp (MvPolynomial.aeval (R := k) x)) := by
    rw [MvPolynomial.comp_aeval]
    exact h
  rintro ⟨a, ha⟩ ⟨b, hb⟩ e
  change f a = f b at e
  apply Subtype.ext
  change a = b
  unfold R at ha hb
  rw [Algebra.adjoin_range_eq_range_aeval] at ha hb
  obtain ⟨p, rfl⟩ := ha
  obtain ⟨q, rfl⟩ := hb
  rw [show p = q from hj e]

theorem injective_of_algebraicIndependent [Finite ι]
    (f : A →ₐ[k] B) (hi : AlgebraicIndependent k (f ∘ x)) (h : enatTrdeg k A ≤ ENat.card ι) :
    Injective f :=
  injective_of_isTranscendenceBasis (isTranscendenceBasis_of_enatTrdeg_le (hi.of_comp f) h) f hi

theorem injective_of_surjective_of_enatTrdeg_le [FaithfulSMul k B]
    (fin : enatTrdeg k A < ⊤) (f : A →ₐ[k] B) (hf : Surjective f)
    (h : enatTrdeg k A ≤ enatTrdeg k B) :
    Injective f := by
  let n := (enatTrdeg k A).toNat
  have e : enatTrdeg k A = n := (ENat.natCast_toNat fin.ne).symm
  obtain ⟨y, hy⟩ := natCast_le_enatTrdeg_iff.mp (e.ge.trans h)
  choose x hx using fun i ↦ hf (y i)
  exact injective_of_algebraicIndependent (x := x) f (by rwa [show f ∘ x = y from funext hx])
    (by simp [e])

/-- If the image has the same finite transcendence degree as the domain, the
algebra map is injective. -/
theorem injective_of_enatTrdeg_range [FaithfulSMul k B]
    (fin : enatTrdeg k A < ⊤) (f : A →ₐ[k] B) (h : enatTrdeg k A ≤ enatTrdeg k f.range) :
    Injective f := by
  have : FaithfulSMul k f.range :=
    (faithfulSMul_iff_algebraMap_injective k f.range).mpr fun _ _ he ↦
      FaithfulSMul.algebraMap_injective k B (congrArg Subtype.val he)
  have hi :=
    injective_of_surjective_of_enatTrdeg_le fin f.rangeRestrict f.rangeRestrict_surjective h
  exact fun _ _ he ↦ hi (Subtype.ext he)

end

end OAI.RingTheory.Dimension
