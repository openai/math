module

public import OAI.RingTheory.Dimension.FiniteType
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Krull dimension and transcendence degree over a field

For a nonzero finite type algebra, `ringKrullDim_eq_enatTrdeg` identifies
Krull dimension with transcendence degree. The upper bound follows by
specializing along chains of primes. For the lower bound, pass to a domain
quotient and apply Noether normalization and going down.

For an essentially finite type local algebra, `ringKrullDim_add_enatTrdeg`
adds the transcendence degree of the residue field to the local dimension.
Lifting a transcendence basis of that residue field reduces the proof to
the case of an algebraic residue extension.
-/

@[expose] public section

noncomputable section

namespace OAI.RingTheory.Dimension

open Function Set IsLocalRing

variable (k : Type*) {A : Type*} [Field k] [CommRing A] [Algebra k A]

/-! ### Upper bound -/

theorem enatTrdeg_quotient_antitone {I J : Ideal A} (h : I ≤ J) :
    enatTrdeg k (A ⧸ J) ≤ enatTrdeg k (A ⧸ I) :=
  enatTrdeg_le_of_surjective (Ideal.Quotient.factorₐ k h) (Ideal.Quotient.factor_surjective h)

theorem enatTrdeg_quotient_add_one_le {P J : Ideal A} [P.IsPrime] (h : P < J) (hj : J ≠ ⊤) :
    enatTrdeg k (A ⧸ J) + 1 ≤ enatTrdeg k (A ⧸ P) := by
  rcases eq_top_or_lt_top (enatTrdeg k (A ⧸ P)) with e | fin
  · rw [e]; exact le_top
  have := Ideal.Quotient.nontrivial_iff.mpr hj
  apply Order.add_one_le_of_lt
  by_contra! h'
  have hi := injective_of_surjective_of_enatTrdeg_le fin (Ideal.Quotient.factorₐ k h.le)
    (Ideal.Quotient.factor_surjective h.le) h'
  refine h.not_ge fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mp (hi ?_)
  rw [Ideal.Quotient.factorₐ_apply_mk, map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hx

private theorem length_add_enatTrdeg_le (s : LTSeries (PrimeSpectrum A)) :
    ↑s.length + enatTrdeg k (A ⧸ s.last.asIdeal) ≤ enatTrdeg k A := by
  induction s using RelSeries.inductionOn' with
  | singleton x => simpa using! enatTrdeg_quotient_le k x.asIdeal
  | snoc s x hx ih =>
    rw [RelSeries.last_snoc, RelSeries.snoc_length, Nat.cast_add, Nat.cast_one,
      add_assoc, add_comm 1]
    refine le_trans (add_le_add le_rfl ?_) ih
    exact enatTrdeg_quotient_add_one_le k hx x.isPrime.ne_top

theorem height_add_enatTrdeg_quotient_le (P : Ideal A) [hp : P.IsPrime] :
    P.height + enatTrdeg k (A ⧸ P) ≤ enatTrdeg k A := by
  rcases eq_top_or_lt_top (enatTrdeg k A) with e | fin
  · rw [e]; exact le_top
  have hf := ((enatTrdeg_quotient_le k P).trans_lt fin).ne
  rw [← tsub_add_cancel_of_le (enatTrdeg_quotient_le k P), ENat.add_le_add_iff_right hf]
  have e : P.height = Order.height (⟨P, hp⟩ : PrimeSpectrum A) :=
    PrimeSpectrum.height_eq_orderHeight ⟨P, hp⟩
  rw [e]
  refine Order.height_le fun s hs ↦ ?_
  rw [← ENat.add_le_add_iff_right hf, tsub_add_cancel_of_le (enatTrdeg_quotient_le k P)]
  rw [← show s.last.asIdeal = P by rw [hs]]
  exact length_add_enatTrdeg_le k s

theorem height_le_enatTrdeg (P : Ideal A) [P.IsPrime] : P.height ≤ enatTrdeg k A :=
  le_self_add.trans (height_add_enatTrdeg_quotient_le k P)

variable (A) in
theorem ringKrullDim_le_enatTrdeg : ringKrullDim A ≤ (enatTrdeg k A : WithBot ℕ∞) :=
  (ringKrullDim_le_iff_height_le _).mpr fun P _ ↦ WithBot.coe_le_coe.mpr (height_le_enatTrdeg k P)

/-! ### Maximal ideals in affine domains -/

private theorem le_height_maximal_mvPolynomial (n : ℕ) (P : Ideal (MvPolynomial (Fin n) k))
    [P.IsMaximal] : ↑n ≤ P.height := by
  induction n with
  | zero => exact bot_le
  | succ n ih =>
    let e := (MvPolynomial.finSuccEquiv k n).toRingEquiv
    have : (P.map e).IsMaximal := Ideal.map_isMaximal_of_equiv e
    let p := (P.map e).under (MvPolynomial (Fin n) k)
    have : p.IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing _
    rw [← e.height_map, Polynomial.height_eq_height_add_one p, Nat.cast_succ]
    exact add_le_add (ih p) le_rfl

/-- Every maximal ideal in an affine domain has height equal to the transcendence degree. -/
theorem height_eq_enatTrdeg_of_isMaximal [Algebra.FiniteType k A] [IsDomain A]
    (P : Ideal A) [P.IsMaximal] : P.height = enatTrdeg k A := by
  refine le_antisymm (height_le_enatTrdeg k P) ?_
  obtain ⟨n, f, hf, hi⟩ := exists_integral_inj_algHom_of_fg k A
  algebraize [f.toRingHom]
  let R := MvPolynomial (Fin n) k
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).mpr hf
  have : (P.under R).IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal P
  have := Algebra.EssFiniteType.isNoetherianRing k A
  rw [enatTrdeg_eq_of_isIntegral k R, enatTrdeg_mvPolynomial,
    Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (P.under R)]
  rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  exact (le_height_maximal_mvPolynomial k n (P.under R)).trans le_self_add

variable {k} in
theorem exists_prime_enatTrdeg_quotient_eq [Nontrivial A] (h : enatTrdeg k A < ⊤) :
    ∃ P : Ideal A, P.IsPrime ∧ enatTrdeg k (A ⧸ P) = enatTrdeg k A := by
  obtain ⟨x, hx⟩ := natCast_le_enatTrdeg_iff.mp (ENat.natCast_toNat h.ne).le
  obtain ⟨P, hp, hi⟩ := exists_prime_quotient_algebraicIndependent hx
  refine ⟨P, hp, le_antisymm (enatTrdeg_quotient_le k P) ?_⟩
  simpa [ENat.natCast_toNat h.ne] using card_le_enatTrdeg hi

variable (A) in
theorem ringKrullDim_eq_enatTrdeg [Algebra.FiniteType k A] [Nontrivial A] :
    ringKrullDim A = (enatTrdeg k A : WithBot ℕ∞) := by
  refine le_antisymm (ringKrullDim_le_enatTrdeg k A) ?_
  obtain ⟨P, hp, e⟩ := exists_prime_enatTrdeg_quotient_eq (enatTrdeg_lt_top k A)
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (A ⧸ P)
  rw [← e, ← height_eq_enatTrdeg_of_isMaximal k m]
  exact Ideal.height_le_ringKrullDim_of_isPrime.trans (ringKrullDim_quotient_le P)

/-! ### Local rings -/

variable (A) in
private theorem enatTrdeg_le_height [IsDomain A] [IsLocalRing A] [h : Algebra.EssFiniteType k A]
    [Algebra.IsAlgebraic k (ResidueField A)] :
    enatTrdeg k A ≤ (maximalIdeal A).height := by
  obtain ⟨B, M, _, _⟩ := (Algebra.essFiniteType_iff_exists_subalgebra k A).mp h
  have : Algebra.IsIntegral B (ResidueField A) := .tower_top k
  have : ((maximalIdeal A).under B).IsMaximal := by
    have H := Algebra.ker_algebraMap_isMaximal_of_isIntegral B (ResidueField A)
    rw [IsScalarTower.algebraMap_eq B A] at H
    rw [← ker_residue]
    exact H
  rw [← IsLocalization.height_under M, height_eq_enatTrdeg_of_isMaximal k]
  exact enatTrdeg_le_of_isLocalization k B A M

variable {k} in
/-- Lifts of algebraically independent residue classes give a rational function field
inside the local ring, since nonzero polynomials in the lifts are units. -/
theorem exists_fractionRing_lift_of_residue [IsLocalRing A] {ι : Type*} {x : ι → A}
    (hx : AlgebraicIndependent k (residue A ∘ x)) :
    ∃ f : FractionRing (MvPolynomial ι k) →ₐ[k] A, ∀ i : ι,
      f (algebraMap (MvPolynomial ι k) _ (MvPolynomial.X i)) = x i := by
  let g := MvPolynomial.aeval (R := k) x
  have hg (p : nonZeroDivisors (MvPolynomial ι k)) : IsUnit (g p) := by
    rw [← residue_ne_zero_iff_isUnit]
    have hi : Injective ((IsScalarTower.toAlgHom k A (ResidueField A)).comp g) := by
      unfold g
      rw [MvPolynomial.comp_aeval]
      exact hx
    exact (map_ne_zero_iff _ hi).mpr (nonZeroDivisors.ne_zero p.2)
  refine ⟨IsLocalization.liftAlgHom hg, fun i ↦ ?_⟩
  rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  exact MvPolynomial.aeval_X _ _

variable (A) in
private theorem enatTrdeg_le_height_add [IsDomain A] [IsLocalRing A] [Algebra.EssFiniteType k A] :
    enatTrdeg k A ≤ (maximalIdeal A).height + enatTrdeg k (ResidueField A) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k (ResidueField A)
  choose x hx using fun i : s ↦ residue_surjective i.val
  have hi : AlgebraicIndependent k (residue A ∘ x) := by
    rw [show residue A ∘ x = Subtype.val from funext hx]
    exact hs.1
  let L := FractionRing (MvPolynomial s k)
  obtain ⟨f, -⟩ := exists_fractionRing_lift_of_residue hi
  change L →ₐ[k] A at f
  algebraize [f.toRingHom]
  have e : enatTrdeg k L = enatTrdeg k (ResidueField A) := by
    rw [enatTrdeg_fractionRing, enatTrdeg_mvPolynomial, enatTrdeg_eq_card hs]
  have fin := (enatTrdeg_le_of_faithfulSMul k L A).trans_lt (enatTrdeg_lt_top k A)
  have := isAlgebraic_of_enatTrdeg_le fin e.ge
  have := Algebra.EssFiniteType.of_comp k L A
  rw [← enatTrdeg_add_eq k L A, e, add_comm]
  exact add_le_add (enatTrdeg_le_height L A) le_rfl

variable (A) in
theorem maximalIdeal_height_add_enatTrdeg [IsLocalRing A] [Algebra.EssFiniteType k A] :
    (maximalIdeal A).height + enatTrdeg k (ResidueField A) = enatTrdeg k A := by
  apply le_antisymm
  · exact height_add_enatTrdeg_quotient_le k (maximalIdeal A)
  obtain ⟨P, hp, e⟩ := exists_prime_enatTrdeg_quotient_eq (enatTrdeg_lt_top k A)
  have : IsLocalRing (A ⧸ P) := .of_surjective' _ Ideal.Quotient.mk_surjective
  rw [← e]
  refine (enatTrdeg_le_height_add k (A ⧸ P)).trans (add_le_add ?_ ?_)
  · rw [← WithBot.coe_le_coe, maximalIdeal_height_eq_ringKrullDim,
      maximalIdeal_height_eq_ringKrullDim]
    exact ringKrullDim_quotient_le P
  · let f := Ideal.Quotient.mkₐ k P
    have hf : Surjective f := Ideal.Quotient.mkₐ_surjective _ _
    have : IsLocalHom f := ⟨(IsLocalHom.of_surjective f.toRingHom hf).1⟩
    apply enatTrdeg_le_of_surjective (ResidueField.mapAlgHom f)
    intro x
    obtain ⟨x, rfl⟩ := residue_surjective x
    obtain ⟨x, rfl⟩ := hf x
    exact ⟨_, ResidueField.mapAlgHom_residue f x⟩

variable (A) in
/-- The dimension formula for an essentially finite type local algebra over a field. -/
theorem ringKrullDim_add_enatTrdeg [IsLocalRing A] [Algebra.EssFiniteType k A] :
    ringKrullDim A + (enatTrdeg k (ResidueField A) : WithBot ℕ∞) =
      (enatTrdeg k A : WithBot ℕ∞) := by
  rw [← maximalIdeal_height_eq_ringKrullDim, ← WithBot.coe_add, maximalIdeal_height_add_enatTrdeg]

/-! ### Arbitrary primes -/

theorem enatTrdeg_residueField (P : Ideal A) [P.IsPrime] :
    enatTrdeg k P.ResidueField = enatTrdeg k (A ⧸ P) :=
  enatTrdeg_of_isFractionRing ..

theorem enatTrdeg_atPrime [IsDomain A] (P : Ideal A) [P.IsPrime] :
    enatTrdeg k (Localization.AtPrime P) = enatTrdeg k A :=
  enatTrdeg_of_isLocalization k A _ _ P.primeCompl_le_nonZeroDivisors

variable [Algebra.EssFiniteType k A]

theorem height_add_enatTrdeg_eq_atPrime (P : Ideal A) [P.IsPrime] :
    P.height + enatTrdeg k P.ResidueField = enatTrdeg k (Localization.AtPrime P) := by
  rw [← WithBot.coe_inj, WithBot.coe_add,
    ← IsLocalization.AtPrime.ringKrullDim_eq_height P (Localization.AtPrime P)]
  exact ringKrullDim_add_enatTrdeg k (Localization.AtPrime P)

/-- In an essentially finite type domain, the height of a prime complements the
transcendence degree of its residue field. -/
theorem height_add_enatTrdeg_residueField [IsDomain A] (P : Ideal A) [P.IsPrime] :
    P.height + enatTrdeg k P.ResidueField = enatTrdeg k A := by
  rw [height_add_enatTrdeg_eq_atPrime, enatTrdeg_atPrime]

theorem height_add_enatTrdeg_quotient [IsDomain A] (P : Ideal A) [P.IsPrime] :
    P.height + enatTrdeg k (A ⧸ P) = enatTrdeg k A := by
  rw [← enatTrdeg_residueField, height_add_enatTrdeg_residueField]

variable (A) in
include k in
theorem finiteRingKrullDim_of_essFiniteType [Nontrivial A] : FiniteRingKrullDim A := by
  rw [finiteRingKrullDim_iff_ne_bot_and_top]
  exact ⟨((WithBot.bot_lt_coe _).trans_le ringKrullDim_nonneg_of_nontrivial).ne',
    ((ringKrullDim_le_enatTrdeg k A).trans_lt (WithBot.coe_lt_coe.mpr (enatTrdeg_lt_top k A))).ne⟩

end OAI.RingTheory.Dimension
