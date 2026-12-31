module

public import OAI.NumberTheory.Langlands.PrimeFact
public import OAI.NumberTheory.Langlands.GaloisBasic
public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Split imaginary quadratic fields

Construction used for label polygons (Paper 7): given a finite extension of ℚ in a chosen
algebraic closure and any prime p, produce an imaginary quadratic field split at p
(in the form of an embedding into ℚ_p) and linearly disjoint from that extension.
-/

public section

namespace OAI.NumberTheory.Langlands

open Algebra IntermediateField NumberField

variable (p : ℕ) [Fact p.Prime]

section
open Filter Topology

private lemma modulus :
    ∃ d : ℕ, d ≠ 0 ∧ ∀ r : ℕ, (d:ℤ) ∣ -1-r → ∃ x : ℚ_[p], x ^ 2 = -r := by
  have hsq : Set.range (fun x : ℚ_[p] => x ^ 2) ∈ 𝓝 1 := by
    have hm := (hasStrictDerivAt_pow 2 (1 : ℚ_[p])).map_nhds_eq (by norm_num)
    rw [one_pow] at hm
    rw [← hm]
    exact range_mem_map
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp hsq
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε
    (Padic.norm_p_lt_one (p := p))
  refine ⟨p^k, pow_ne_zero k (Fact.out (p := p.Prime)).ne_zero, fun r hm => hb ?_⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm_neg_add, ← sub_eq_add_neg]
  obtain ⟨m, hm⟩ := hm
  have h : (-1 : ℚ_[p]) - r = (p : ℚ_[p]) ^ k * m := by exact_mod_cast hm
  rw [h, norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (by positivity) (Padic.norm_int_le_one m)).trans_lt hk

private lemma infinite_neg_square (s : Finset Nat.Primes) :
    Set.Infinite {r : ℕ | r.Prime ∧ ∀ p : Nat.Primes, p ∈ s → ∃ x : ℚ_[p.val], x ^ 2 = -r} := by
  choose d hd h using fun p : Nat.Primes => modulus p.val
  apply Set.infinite_iff_exists_gt.mpr
  intro n
  obtain ⟨r, hr, hr', hm⟩ := Nat.forall_exists_prime_gt_and_zmodEq n
    (show (∏ p ∈ s, d p) ≠ 0 from Finset.prod_ne_zero_iff.mpr (fun p _ => hd p))
    (a := -1) ⟨-1, 0, by ring⟩
  refine ⟨r, ⟨hr', fun p hp => h p r (dvd_trans ?_ hm.dvd)⟩, hr⟩
  exact_mod_cast Finset.dvd_prod_of_mem d hp

end

private lemma primes_eq_of_square {r s : ℕ} (hr : r.Prime) (hs : s.Prime)
    (x : ℚ) (h : x ^ 2 = r * (s : ℚ)) : r = s := by
  by_contra hn
  have : Fact r.Prime := ⟨hr⟩
  have hv := congrArg (padicValRat r) h
  rw [padicValRat.pow, padicValRat.mul (by exact_mod_cast hr.ne_zero)
      (by exact_mod_cast hs.ne_zero), padicValRat.self hr.one_lt,
      padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd
      ((Nat.prime_dvd_prime_iff_eq hr hs).not.mpr hn)] at hv
  omega

variable {Q : Type} [Field Q] [CharZero Q] [IsAlgClosure ℚ Q]

private lemma finite_neg_square (E : IntermediateField ℚ Q) [FiniteDimensional ℚ E] :
    Set.Finite {r : ℕ | r.Prime ∧ ∃ x ∈ E, x ^ 2 = -r} := by
  let S := {r : ℕ | r.Prime ∧ ∃ x ∈ E, x ^ 2 = -r}
  choose x hx hx' using fun r : S => r.property.2
  let f (r : S) : Set (E →ₐ[ℚ] Q) := {σ | σ ⟨x r, hx r⟩ = x r}
  refine Set.finite_coe_iff.mp (Finite.of_injective f ?_)
  intro r s h
  have : x r * x s ∈ Set.range (algebraMap ℚ Q) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro g
    have iff' : g (x r) = x r ↔ g (x s) = x s :=
      Set.ext_iff.mp h (g.toAlgHom.comp E.val)
    rw [map_mul]
    by_cases h : g (x r) = x r
    · rw [h, iff'.mp h]
    · have disj (t : S) : g (x t) = x t ∨ g (x t) = -x t :=
        sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow, hx', map_neg, map_natCast])
      rw [(disj r).resolve_left h, (disj s).resolve_left (iff'.not.mp h), neg_mul_neg]
  obtain ⟨q, hq⟩ := this
  apply Subtype.ext
  apply primes_eq_of_square r.property.1 s.property.1 q
  apply (algebraMap ℚ Q).injective
  rw [map_pow, hq, mul_pow, hx', hx', map_mul, map_natCast, map_natCast, neg_mul_neg]

section
open Polynomial

private lemma sq_minpoly {F K : Type} [Field F] [Field K] [Algebra F K]
    {r : ℕ} (hr : ∀ y : F, y ^ 2 ≠ -r)
    {x : K} (hx : x ^ 2 = -r) : minpoly F x = X ^ 2 - C (-(r : F)) :=
  (minpoly.eq_of_irreducible_of_monic
    (X_pow_sub_C_irreducible_of_prime Nat.prime_two hr)
    (by simp [hx]) (monic_X_pow_sub_C _ (by decide))).symm

private lemma sq_disjoint (E : IntermediateField ℚ Q) [FiniteDimensional ℚ E]
    {x : Q} (h : Module.finrank ℚ ℚ⟮x⟯ = 2)
    {r : ℕ} (hr : ∀ y : E, y ^ 2 ≠ -r) (hx : x ^ 2 = -r) :
    E.LinearDisjoint ℚ⟮x⟯ := by
  have hx' := IsIntegral.tower_top (A := E) (Algebra.IsIntegral.isIntegral (R := ℚ) x)
  have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ) x)
  apply LinearDisjoint.of_finrank_sup
  have : E⟮x⟯.restrictScalars ℚ = E ⊔ ℚ⟮x⟯ := by
    refine (IntermediateField.restrictScalars_adjoin ℚ E {x}).trans ?_
    rw [IntermediateField.adjoin_union,
      IntermediateField.adjoin_self]
  rw [← this]
  change Module.finrank ℚ E⟮x⟯ = _
  rw [← Module.finrank_mul_finrank ℚ E, h, adjoin.finrank hx', sq_minpoly hr hx,
    natDegree_X_pow_sub_C]

theorem exists_split_imaginary_quadratic_many
    (s : Finset Nat.Primes) {A : Set ℕ} (hA : A.Finite)
    (E : IntermediateField ℚ Q) [FiniteDimensional ℚ E] :
    ∃ M : IntermediateField ℚ Q,
      IsQuadraticExtension ℚ M ∧ IsCMField M ∧
      (∀ p : Nat.Primes, p ∈ s → Nonempty (M →+* ℚ_[p.val])) ∧ E.LinearDisjoint M ∧
      ∃ r : ℕ, r.Prime ∧ r ∉ A ∧ ∃ x : M, x ^ 2 = -r := by
  obtain ⟨r, ⟨hr, hs⟩, hr'⟩ :=
    (infinite_neg_square s).exists_notMem_finite ((finite_neg_square E).union hA)
  have hE (z : E) : z ^ 2 ≠ -r := by
    intro hz
    apply hr'
    left
    exact ⟨hr, z, z.property, by simpa using congrArg E.val hz⟩
  have hn (z : ℚ) : z ^ 2 ≠ -r := ne_of_gt ((neg_neg_of_pos
    (by exact_mod_cast hr.pos : 0 < (r : ℚ))).trans_le (sq_nonneg z))
  have : IsAlgClosed Q := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (-(r : Q)) (n := 2) (by decide)
  have ha := Algebra.IsIntegral.isIntegral (R := ℚ) x
  have hm := sq_minpoly hn hx
  have hdim : Module.finrank ℚ ℚ⟮x⟯ = 2 := by
    rw [adjoin.finrank ha, hm, natDegree_X_pow_sub_C]
  have hq : IsQuadraticExtension ℚ ℚ⟮x⟯ := ⟨hdim⟩
  let z : ℚ⟮x⟯ := ⟨x, mem_adjoin_simple_self ℚ x⟩
  have hz : z ^ 2 = -r := by
    apply (ℚ⟮x⟯).val.injective
    rw [map_pow, map_neg, map_natCast]
    exact hx
  refine ⟨ℚ⟮x⟯, hq, ?_, ?_, sq_disjoint E hdim hE hx,
    r, hr, (fun h => hr' (.inr h)), z, hz⟩
  · have : IsTotallyComplex ℚ⟮x⟯ := by
      constructor
      intro v
      rw [InfinitePlace.isComplex_iff]
      intro h
      have ht : 0 < (r : ℝ) := by exact_mod_cast hr.pos
      have : (h.embedding z) ^ 2 = -r := by rw [← map_pow, hz, map_neg, map_natCast]
      exact not_lt_of_ge (sq_nonneg _) (this.trans_lt (neg_neg_of_pos ht))
    exact IsCMField.ofCMExtension ℚ _
  · intro p hp
    obtain ⟨y,hy⟩ := hs p hp
    refine ⟨(AdjoinRoot.lift (algebraMap ℚ ℚ_[p.val]) y (f := minpoly ℚ x) ?_).comp
      (adjoinRootEquivAdjoin ℚ ha).symm.toRingEquiv.toRingHom⟩
    rw [hm]
    simp [hy]

theorem exists_split_imaginary_quadratic (E : IntermediateField ℚ Q)
    [FiniteDimensional ℚ E] :
    ∃ M : IntermediateField ℚ Q,
      IsQuadraticExtension ℚ M ∧ IsCMField M ∧
      Nonempty (M →+* ℚ_[p]) ∧ E.LinearDisjoint M := by
  let q : Nat.Primes := ⟨p, Fact.out⟩
  obtain ⟨M,h2,hc,hs,hd,_⟩ :=
    exists_split_imaginary_quadratic_many {q} Set.finite_empty E
  exact ⟨M,h2,hc,hs q (by simp),hd⟩

end
end OAI.NumberTheory.Langlands
