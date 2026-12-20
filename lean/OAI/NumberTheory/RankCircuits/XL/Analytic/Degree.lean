module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Far
public import Mathlib.RingTheory.Adjoin.Polynomial.Bivariate

/-!
# Finiteness over a rational function field
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart
open UpperHalfPlane OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve
open scoped LaurentSeries

open IntermediateField
open Polynomial hiding X

abbrev baseOf (z : X) := IntermediateField.adjoin ℂ ({z} : Set X)

def LowDegree (F : Type*) {S : Type*} [Field F] [Field S] [Algebra F S] (x : S) (d : ℕ) :
    Prop := ∃ p : Polynomial F, p ≠ 0 ∧ p.natDegree ≤ d ∧ aeval x p = 0

lemma LowDegree.trans (F : Type*) {K S : Type*} [Field F] [Field K] [Field S]
    [Algebra F K] [Algebra F S] [Algebra K S] [IsScalarTower F K S] [FiniteDimensional F K]
    {x : S} {d : ℕ} (h : LowDegree K x d) : LowDegree F x (Module.finrank F K * d) := by
  obtain ⟨p, hp, hd, he⟩ := h
  have hx : IsIntegral K x := IsAlgebraic.isIntegral ⟨p, hp, he⟩
  let L := K⟮x⟯
  have : FiniteDimensional K L := adjoin.finiteDimensional hx
  have : FiniteDimensional F L := FiniteDimensional.trans F K L
  let i := L.val.restrictScalars F
  let y : L := ⟨x, mem_adjoin_simple_self K x⟩
  refine ⟨minpoly F y, minpoly.ne_zero (IsIntegral.of_finite F y), ?_, ?_⟩
  case refine_2 =>
    change (aeval (i y)) _ = _
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]
  refine (minpoly.natDegree_le y).trans ?_
  rw [← Module.finrank_mul_finrank F K, adjoin.finrank hx]
  exact Nat.mul_le_mul_left _ ((natDegree_le_of_dvd (minpoly.dvd _ _ he) hp).trans hd)

lemma full_one_le {R : Subfield X} (hc : ∀ c, constX c ∈ R) (hj : jX ∈ R) :
    full 1 ≤ R := by
  have mem (p : Polynomial ℂ) : aeval jX p ∈ R := by
    induction p using Polynomial.induction_on' with
    | add _ _ a b => rw [map_add]; exact add_mem a b
    | monomial n c =>
        rw [← C_mul_X_pow_eq_monomial, map_mul, aeval_C, map_pow, aeval_X]
        exact mul_mem (hc _) (pow_mem hj n)
  intro x hx
  obtain ⟨p, q, _, rfl⟩ := rational_level_one hx
  exact div_mem (mem p) (mem q)

lemma lowDegree_of_j (K : Type*) [Field K] [Algebra K X]
    (hc : ∀ c, constX c ∈ (algebraMap K X).fieldRange)
    (hj : jX ∈ (algebraMap K X).fieldRange)
    (x : X) : LowDegree K x (conjugates x).natDegree := by
  have h : conjugates x ∈ lifts (algebraMap K X) :=
    (lifts_iff_coeff_lifts _).mpr (fun i => full_one_le hc hj (conjugates_full x i))
  obtain ⟨p, hp⟩ := (mem_lifts _).mp h
  refine ⟨p, ?_, ?_, ?_⟩
  · rintro rfl
    exact (monic_conjugates x).ne_zero (hp.symm.trans (Polynomial.map_zero _))
  · rw [← hp, natDegree_map_eq_of_injective (algebraMap K X).injective]
  · rw [aeval_def, ← eval_map, hp, eval_conjugates]

lemma baseOf_const (z : X) (c) : constX c ∈ (algebraMap (baseOf z) X).fieldRange :=
  ⟨⟨_, (baseOf z).algebraMap_mem c⟩, rfl⟩

lemma isAlgebraic_j (z : X) : IsAlgebraic (baseOf jX) z := by
  obtain ⟨p, hp, _, he⟩ := lowDegree_of_j (baseOf jX) (baseOf_const jX)
    ⟨⟨_, mem_adjoin_simple_self ℂ jX⟩, rfl⟩ z
  exact ⟨p, hp, he⟩

-- The exchange via IsAlgebraic.adjoin_singleton follows Mathlib’s isAlgebraic_X_over_adjoin_transcendental.
lemma j_isAlgebraic (z : X) (hz : Transcendental ℂ z) :
    IsAlgebraic (baseOf z) jX :=
  isAlgebraic_adjoin_iff.mpr (IsAlgebraic.adjoin_singleton jX_transc hz
    (isAlgebraic_adjoin_iff.mp (isAlgebraic_j z)))

lemma degree (z : X) (hz : z ∉ Set.range constX) (N : ℕ) (hn : 0 < N) :
    ∃ D : ℕ, ∀ x ∈ full N, LowDegree (baseOf z) x D := by
  let K := baseOf z
  let L := IntermediateField.adjoin (↥K) ({jX} : Set X)
  have h : FiniteDimensional (↥K) L :=
    adjoin.finiteDimensional (j_isAlgebraic z (fun h => hz (const_of_alg h))).isIntegral
  have : NeZero N := ⟨hn.ne'⟩
  obtain ⟨D, hD⟩ := conjugates_degree N
  have hc (c) : constX c ∈ (algebraMap (↥L) X).fieldRange := by
    obtain ⟨y, hy⟩ := baseOf_const z c
    exact ⟨⟨_, L.algebraMap_mem y⟩, hy⟩
  refine ⟨Module.finrank (↥K) L * D, fun x hx => ?_⟩
  obtain ⟨p, hp, hd, he⟩ := lowDegree_of_j L hc
    ⟨⟨_, mem_adjoin_simple_self (↥K) jX⟩, rfl⟩ x
  exact LowDegree.trans (↥K) (K := ↥L) ⟨p, hp, hd.trans (hD x hx), he⟩

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
