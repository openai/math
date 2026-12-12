module

public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Coefficient

public import OAI.NumberTheory.Transcendence.Geo.Smooth.Regular
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import OAI.NumberTheory.Transcendence.Geo.Proj.Chart

/-!
# Orders in regular local rings

Symbols computed as homogeneous forms with respect to a regular system of
parameters. The key independence uses the generic relations `x i = T * X i`
and height. Deduce multiplicativity of order.

Auxiliary for a volume bound, Paper 6.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.CNL

namespace Orders
open MvPolynomial IsLocalRing Function

variable {A : Type*} [CommRing A] [IsRegularLocalRing A]
  {m n : ℕ}

local notation "𝔪" => maximalIdeal A
local notation "κ" => ResidueField A
local notation "ι" => Fin (embeddingDim A)

section

variable {x : Fin (embeddingDim A) → A} (hx : Ideal.span (Set.range x) = maximalIdeal A)
include hx

local notation "B" => MvPolynomial ι A
local notation "S" => Polynomial B
local notation "t" => (Polynomial.X : S)
local notation "special" => RingHom.comp (map (σ := ι) (residue A)) Polynomial.constantCoeff

private lemma height_lower (q : Ideal S) [q.IsPrime]
    (hxq : ∀ i, Polynomial.C (C (x i)) ∈ q) (ht : t ∈ q) :
    (embeddingDim A : ℕ∞) < q.height := by
  let p := q.comap Polynomial.C
  let q₀ := p.map Polynomial.C
  have lt : q₀ < q := by
    refine lt_of_le_not_ge Ideal.map_comap_le fun h ↦ ?_
    have one := Ideal.mem_map_C_iff.mp (h ht) 1
    rw [Polynomial.coeff_X_one] at one
    exact Ideal.IsPrime.ne_top' ((Ideal.eq_top_iff_one _).mpr one)
  have : q₀.LiesOver 𝔪 := by
    refine ⟨(maximalIdeal.isMaximal A).eq_of_le Ideal.IsPrime.ne_top' ?_⟩
    rw [← hx]
    exact Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i ↦
      Ideal.mem_map_of_mem Polynomial.C (show C (x i) ∈ p from hxq i))
  have := Module.Flat.trans A B S
  apply lt_of_le_of_lt _ (Ideal.height_strict_mono_of_isPrime lt)
  rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown 𝔪 q₀,
    (regular_iff A).mp ‹_›]
  exact le_self_add

private lemma chart :
    ∃ q : Ideal S, q.IsPrime ∧ t ∉ q ∧ q ≤ RingHom.ker special ∧
      ∀ i, Polynomial.C (C (x i)) - t * Polynomial.C (X i) ∈ q := by
  let rel i := Polynomial.C (C (x i)) - t * Polynomial.C (X i)
  have sub : Ideal.span (Set.range rel) ≤ RingHom.ker special := by
    refine Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ ?_)
    have hx' := (residue_eq_zero_iff _).mpr (hx.le (Ideal.subset_span (Set.mem_range_self i)))
    simp [RingHom.mem_ker, rel, hx']
  have := RingHom.ker_isPrime special
  obtain ⟨q, hq, hq'⟩ := Ideal.exists_minimalPrimes_le sub
  have hrel (i) : rel i ∈ q := hq.1.2 (Ideal.subset_span (Set.mem_range_self _))
  have := hq.1.1
  refine ⟨q, this, ?_, hq', hrel⟩
  intro ht
  have hlt := height_lower hx q
    (fun i ↦ by simpa [rel] using add_mem (hrel i) (q.mul_mem_right (Polynomial.C (X i)) ht)) ht
  have hle := Ideal.height_le_ncard_of_mem_minimalPrimes_span (Set.finite_range _) hq
  refine (hlt.trans_le hle).not_ge (Nat.cast_le.mpr ?_)
  rw [← Set.image_univ]
  exact (Set.ncard_image_le Set.finite_univ).trans (by simp)

lemma mem_iff {a : A} : a ∈ 𝔪 ^ n ↔ ∃ P : B, P.IsHomogeneous n ∧ eval x P = a := by
  rw [← hx]
  exact Ideal.mem_span_pow_iff_exists_isHomogeneous _ _

lemma symbol_zero {P : B} (hP : P.IsHomogeneous n)
    (he : eval x P ∈ 𝔪 ^ (n+1)) :
    map (residue A) P = 0 := by
  obtain ⟨q, hq, ht, sub, heq⟩ := chart hx
  obtain ⟨Q, hQ, h⟩ := (mem_iff hx).mp he
  let f := Ideal.Quotient.mk q
  let g := f.comp Polynomial.C
  have scale (r) (U : B) (hU : U.IsHomogeneous r) :
      g (C (eval x U)) = (f t) ^ r * g U := by
    refine AlgebraicGeometry.PSpace.hom_eval_scale hU ((g.comp C).comp (eval x)) g (f t)
      (fun a ↦ by simp) (fun i ↦ ?_)
    simp only [g, RingHom.comp_apply, eval_X, ← map_mul]
    exact Ideal.Quotient.eq.mpr (heq i)
  have eq := scale _ Q hQ
  rw [h, scale _ P hP, pow_succ] at eq

  have hft : f t ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp ht
  have eq' : f (Polynomial.C P) = f (t * Polynomial.C Q) :=
    (mul_left_cancel₀ (pow_ne_zero n hft)
      (eq.trans (mul_assoc (f t ^ n) (f t) (g Q)))).trans (map_mul f _ _).symm
  have := sub (Ideal.Quotient.eq.mp eq')
  simpa using this

lemma symbol_zero_iff {P : B} (hP : P.IsHomogeneous n) :
    map (residue A) P = 0 ↔ eval x P ∈ 𝔪 ^ (n+1) := by
  refine ⟨fun he ↦ ?_, symbol_zero hx hP⟩
  rw [P.as_sum, map_sum, pow_succ']
  refine Ideal.sum_mem _ fun d hd ↦ ?_
  have hd' : d.degree = n := by
    by_contra hh
    exact mem_support_iff.mp hd (hP.coeff_eq_zero hh)
  have hd'' : coeff d P ∈ 𝔪 := by
    rw [← residue_eq_zero_iff, ← coeff_map_apply, he, coeff_zero_apply]
  rw [show monomial d (coeff d P) = C (coeff d P) * monomial d 1 by simp only [
    monomial_eq, map_one, one_mul], map_mul, eval_C]
  exact Ideal.mul_mem_mul hd'' ((mem_iff hx).mpr ⟨_, isHomogeneous_monomial _ hd', rfl⟩)

end

variable (A) in
lemma params : ∃ x : ι → A, Ideal.span (Set.range x) = 𝔪 := by
  obtain ⟨s, hs, e⟩ := (IsNoetherian.noetherian 𝔪).exists_span_finset_card_eq_spanFinrank
  rw [← embeddingDim_eq_spanFinrank] at hs
  let g : ι ≃ s := (Fintype.equivFinOfCardEq (by simpa)).symm
  refine ⟨Subtype.val ∘ g, ?_⟩
  rw [Set.range_comp, g.surjective.range_eq, Set.image_univ, Subtype.range_val]
  exact e

/-- Exact order. -/
structure HasOrder (a : A) (n : ℕ) : Prop where
  mem : a ∈ 𝔪 ^ n
  not_mem : a ∉ 𝔪 ^ (n+1)

variable {a b : A}

lemma exists_order_lt (ha : a ∉ 𝔪 ^ n) : ∃ j < n, HasOrder a j := by
  induction n with
  | zero => simp at ha
  | succ n ih =>
    by_cases h : a ∈ 𝔪 ^ n
    · exact ⟨n, Nat.lt_succ_self _, h, ha⟩
    obtain ⟨j, hj, hj'⟩ := ih h
    exact ⟨_, Nat.lt_succ_of_lt hj, hj'⟩

lemma exists_order (ha : a ≠ 0) : ∃ n, HasOrder a n := by
  change a ∉ (⊥ : Ideal A) at ha
  rw [← Ideal.iInf_pow_eq_bot_of_isLocalRing 𝔪 Ideal.IsPrime.ne_top',
    Ideal.mem_iInf, not_forall] at ha
  obtain ⟨j, -, hj⟩ := exists_order_lt ha.choose_spec
  exact ⟨_, hj⟩

lemma order_one : HasOrder (1 : A) 0 :=
  ⟨by simp, by rw [pow_one]; exact fun h ↦ h isUnit_one⟩

namespace HasOrder

lemma ne_zero (ha : HasOrder a m) : a ≠ 0 := fun e ↦ ha.not_mem (by rw [e]; exact zero_mem _)

lemma ge (ha : HasOrder a m) (h : a ∈ 𝔪 ^ n) : n ≤ m :=
  le_of_not_gt fun hm ↦ ha.not_mem (Ideal.pow_le_pow_right hm h)

lemma mul (ha : HasOrder a m) (hb : HasOrder b n) : HasOrder (a * b) (m+n) := by
  obtain ⟨x, hx⟩ := params A
  obtain ⟨P, hP, rfl⟩ := (mem_iff hx).mp ha.mem
  obtain ⟨Q, hQ, rfl⟩ := (mem_iff hx).mp hb.mem
  rw [← map_mul]
  refine ⟨(mem_iff hx).mpr ⟨_, hP.mul hQ, rfl⟩, ?_⟩
  rw [← symbol_zero_iff hx (hP.mul hQ), map_mul, mul_eq_zero,
    symbol_zero_iff hx hP, symbol_zero_iff hx hQ]
  exact not_or.mpr ⟨ha.not_mem, hb.not_mem⟩

lemma pow (ha : HasOrder a m) (n : ℕ) : HasOrder (a ^ n) (m*n) := by
  induction n with
  | zero => rw [pow_zero, mul_zero]; exact order_one
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul ha

lemma cancel (ha : HasOrder a m) (h : a * b ∈ 𝔪 ^ (m+n)) :
    b ∈ 𝔪 ^ n := by
  by_contra hn
  obtain ⟨j, hj, hb⟩ := exists_order_lt hn
  have := (ha.mul hb).ge h
  omega

end HasOrder

lemma mul_pow_mem {a b : A} (ha : a ∈ 𝔪 ^ m) (hb : b ∈ 𝔪 ^ n) :
    a * b ∈ 𝔪 ^ (m+n) := by rw [pow_add]; exact Ideal.mul_mem_mul ha hb

end Orders

end OAI.NumberTheory.Transcendence.Modularity.CNL
