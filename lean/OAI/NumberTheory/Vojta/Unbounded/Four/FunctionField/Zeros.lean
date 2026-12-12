module

public import OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.PrimeIdeals
import Mathlib.RingTheory.RamificationInertia.Basic

/-!
# Sum of orders at zeros

Use the fundamental identity for Dedekind domains (ramification and
inertia). Via inversion this gives finiteness for principal divisors
and degree of poles.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four

namespace FunctionField

open Polynomial IsDedekindDomain Module
open scoped RingTheory IntermediateField

private theorem inertia_one {R S : Type} [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] [Algebra R S] [IsScalarTower K R S]
    [Algebra.FiniteType K S] (p : Ideal R) (m : Ideal S)
    [p.IsMaximal] [m.IsMaximal] [m.LiesOver p] :
    m.inertiaDeg R = 1 := by
  let := Ideal.Quotient.field p
  rw [Ideal.inertiaDeg_eq_of_isMaximal p m, Algebra.finrank_eq_one_iff_bijective_algebraMap]
  refine ⟨(algebraMap (R ⧸ p) (S ⧸ m)).injective, fun y => ?_⟩
  obtain ⟨a, rfl⟩ := constants_surj m y
  exact ⟨algebraMap K _ a, (IsScalarTower.algebraMap_apply K (R ⧸ p) (S ⧸ m) a).symm⟩

variable {F : Type} [Field F] [Algebra K F]

private theorem ord_eq_e {A : Subalgebra K F} [IsDedekindDomain A] [IsFractionRing A F]
    {R : Type} [CommRing R] [Algebra R A] (m : HeightOneSpectrum A)
    (r : R) (hr : algebraMap R A r ≠ 0) :
    (atPrime m).ord (algebraMap A F (algebraMap R A r)) =
    (Ideal.span {r}).ramificationIdx' m.asIdeal := by
  have h : (Ideal.span {r}).map (algebraMap R A) ≠ ⊥ := by
    rw [Ideal.map_span, Set.image_singleton, Ne, Ideal.span_singleton_eq_bot]
    exact hr
  rw [ord_at, m.valuation_of_algebraMap, m.intValuation_eq_exp_neg_multiplicity hr,
    WithZero.log_exp, neg_neg,
    Ideal.IsDedekindDomain.ramificationIdx'_eq_multiplicity h m.isPrime,
    Ideal.map_span, Set.image_singleton]

private theorem zeros [IsCurve F] {x : F} (hx : Nonconstant x) :
    ∃ s : Finset (Place F), (∀ P, P ∈ s ↔ 0 < P.ord x) ∧
      ∑ P ∈ s, P.ord x = finrank K⟮x⟯ F := by
  obtain ⟨_, _, _, hr, A, _, _, _, _, ha, _, _, _, hxA⟩ := chart_full hx
  have := FaithfulSMul.of_field_isFractionRing K[X] A (RatFunc K) F
  let p : Ideal K[X] := Ideal.span {X}
  have hp : p ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp X_ne_zero
  have : p.IsMaximal :=
    ((Ideal.span_singleton_prime X_ne_zero).mpr prime_X).isMaximal hp
  have lies (m : HeightOneSpectrum A) : m.asIdeal.LiesOver p ↔ 0 < (atPrime m).ord x := by
    rw [← (atPrime m).van_iff hx.ne_zero, ← hxA, van_in]
    exact Ideal.liesOver_span_iff m.isPrime.ne_top prime_X
  let t := p.primesOver A
  let : Fintype t := (Algebra.QuasiFinite.finite_primesOver (S := A) p).fintype
  have iff_mem (q : Ideal A) : q ∈ t ↔ q.IsPrime ∧ q.LiesOver p := Iff.rfl
  let prime (q : t) : HeightOneSpectrum A :=
    have := ((iff_mem _).mp q.property).2
    ⟨q.val, ((iff_mem _).mp q.property).1, Ideal.ne_bot_of_liesOver_of_ne_bot hp _⟩
  let f : t ↪ Place F :=
    ⟨fun q => atPrime (prime q), fun _ _ e =>
      Subtype.ext (congrArg HeightOneSpectrum.asIdeal (atPrime_inj e))⟩
  refine ⟨Finset.univ.map f, fun P => ?_, ?_⟩
  · rw [Finset.mem_map]
    constructor
    · rintro ⟨q, -, rfl⟩
      exact (lies (prime q)).mp (((iff_mem _).mp q.property).2)
    · intro hP
      obtain ⟨m, rfl⟩ := ha.surj hP.le
      exact ⟨⟨_, (iff_mem _).mpr ⟨m.isPrime, (lies m).mpr hP⟩⟩, Finset.mem_univ _, rfl⟩
  · rw [Finset.sum_map, ← hr, IsFractionRing.finrank_eq K[X] (RatFunc K) A F,
      ← Ideal.sum_ramification_inertia_eq_finrank p A, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    let m := prime q
    change (atPrime m).ord x = (↑(m.asIdeal.ramificationIdx K[X] * m.asIdeal.inertiaDeg K[X]) : ℤ)
    have : m.asIdeal.LiesOver p := ((iff_mem _).mp q.property).2
    have := HeightOneSpectrum.isMaximal m
    rw [inertia_one p m.asIdeal, mul_one, ← Ideal.ramificationIdx'_eq_ramificationIdx p m.asIdeal hp,
      ← hxA]
    exact ord_eq_e m X (fun e => hx.ne_zero (by rw [← hxA, e]; rfl))

private theorem support : FinitenessOfSupport where
  toPlaceTheory := placeTheory
  finite {F} _ _ _ x := by
    by_cases hx : Nonconstant x
    · obtain ⟨s, hs, -⟩ := zeros hx
      obtain ⟨t, ht, -⟩ := zeros hx.inv
      refine (s.finite_toSet.union t.finite_toSet).subset (fun P (h : P.ord x ≠ 0) => ?_)
      change P ∈ s ∨ P ∈ t
      rw [hs, ht, P.ord_inv]
      omega
    obtain ⟨a, rfl⟩ := not_nonconstant_iff.mp hx
    simp

attribute [local instance] support

open IntermediateField

public theorem divisorTheory : DivisorTheory where
  toFinitenessOfSupport := support
  fdeg_eq {F} _ _ _ x hx := by
    -- Adjoin equality as in FunctionField/Degree.
    have le (z : F) : K⟮z⁻¹⟯ ≤ K⟮z⟯ :=
      adjoin_simple_le_iff.mpr (K⟮z⟯.inv_mem (mem_adjoin_simple_self K z))
    have he : K⟮x⁻¹⟯ = K⟮x⟯ := le_antisymm (le x) (by simpa using le x⁻¹)
    obtain ⟨s, hs, h⟩ := zeros hx.inv
    have heq : (poles x).support = s := by
      ext P
      rw [hs, Finsupp.mem_support_iff, Ne, poles_apply_eq_zero, Place.Reg, P.ord_inv]
      omega
    rw [← Int.ofNat_inj, ← deg_poles, deg_apply, heq, ← he, ← h]
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [hs, P.ord_inv, neg_pos] at hP
    rw [poles_apply_of_neg hP, P.ord_inv]
  separate := separate

end FunctionField

end OAI.NumberTheory.Vojta.Unbounded.Four
