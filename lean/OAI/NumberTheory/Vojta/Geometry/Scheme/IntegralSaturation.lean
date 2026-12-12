module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import OAI.NumberTheory.Vojta.ValuativeCriterion
import all OAI.NumberTheory.Transcendence.CurvePeriods.Approx.Form
import OAI.NumberTheory.Transcendence.Geo.Scheme.Normalize

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Volume

variable {K F : Type} [Field K] [Field F] [Algebra K F]

open scoped Pointwise
open Module

public lemma growth {V : Submodule K F} (h : V.FG)
    {d : ℕ} (hd : Algebra.trdeg K F ≤ d) :
    ∃ C : ℕ, ∀ n : ℕ, finrank K ↥(V^n) ≤ C * (n+1)^d := by
  obtain ⟨s, rfl⟩ := h
  let A := Algebra.adjoin K (s : Set F)
  have : Algebra.FiniteType K A := A.fg_iff_finiteType.mp ⟨s, rfl⟩
  have hdim : ringKrullDim A ≤ d := by
    rw [← trdeg_add_eq K A] at hd
    rw [Algebra.FiniteType.ringKrullDim_eq_trdeg K]
    have := OrderHomClass.mono Cardinal.toENat (le_self_add.trans hd)
    rw [map_natCast] at this
    exact_mod_cast this
  let x (i : s) : A := ⟨i, Algebra.subset_adjoin i.property⟩
  obtain ⟨C, h⟩ := OAI.NumberTheory.Transcendence.CurvePeriods.Approx.Form.growth (k := K) x hdim
  refine ⟨C, fun n => ?_⟩
  obtain ⟨U, _, hr, hm⟩ := h n
  refine (Submodule.finrank_mono ?_).trans
    ((Submodule.finrank_map_le A.val.toLinearMap U).trans hr)
  rw [Submodule.span_pow, Submodule.span_le]
  intro y hy
  obtain ⟨w, rfl⟩ := Set.mem_pow.mp hy
  refine ⟨_, hm n le_rfl w, ?_⟩
  rw [AlgHom.toLinearMap_apply, map_prod, List.prod_ofFn]
  rfl

open Polynomial

private lemma finite_normalization [CharZero K] [Algebra.EssFiniteType K F]
    (R : Subalgebra K F[X]) (h : R.FG) :
    Module.Finite R (integralClosure R F[X]) := by
  let E := FractionRing F[X]
  have : Algebra.EssFiniteType K F[X] := .comp _ F _
  have : Algebra.EssFiniteType F[X] E :=
    .of_isLocalization _ (nonZeroDivisors F[X])
  let S := integralClosure R F[X]
  refine (RingHom.finite_algebraMap (A := R) (B := S)).mp ?_
  let g := (algebraMap F[X] E).comp S.val.toRingHom
  exact RingHom.IsIntegral.finite_of_into_field (g := g) (u := algebraMap K R)
    (fun _ => Algebra.IsIntegral.isIntegral (R := R) _)
    (RingHom.finiteType_algebraMap.mpr (R.fg_iff_finiteType.mp h))
    ((IsFractionRing.injective F[X] E).comp Subtype.val_injective)
    ((RingHom.essFiniteType_algebraMap.mpr ‹Algebra.EssFiniteType K F[X]›).comp
      (RingHom.essFiniteType_algebraMap.mpr ‹Algebra.EssFiniteType F[X] E›))

private lemma cone_mem (s : Set F) (n : ℕ) (x : F)
    (h : ∀ V : ValuationSubring F, (∀ a, algebraMap K F a ∈ V) →
      ∃ y ∈ s, ∃ z ∈ V, x = y^n*z) :
    C x * X^n ∈ integralClosure (Algebra.adjoin K ((fun y => C y * X) '' s)) F[X] := by
  let R := Algebra.adjoin K ((fun y => C y * X) '' s)
  let E := FractionRing F[X]
  let i := algebraMap F[X] E
  change IsIntegral R _
  rw [← isIntegral_algebraMap_iff (B := E)]
  apply isIntegral_of_mem_valuationSubrings
  intro V hV
  have mem (p : F[X]) (hp : p ∈ R) : i p ∈ V := hV ⟨p, hp⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := h (V.comap (i.comp C)) fun a => mem _ (R.algebraMap_mem a)
  rw [map_mul C, map_pow, mul_right_comm _ (C z), ← mul_pow, map_mul, map_pow]
  exact mul_mem (pow_mem (mem _ (Algebra.subset_adjoin ⟨_, hy, rfl⟩)) _) hz

private lemma coeff_mem {s : Set F} {W : Submodule K F} (hs : s ⊆ W)
    (p : F[X]) (hp : p ∈ Algebra.adjoin K ((fun y => C y * X) '' s)) :
    ∀ n : ℕ, p.coeff n ∈ W^n := by
  induction hp using Algebra.adjoin_induction with
  | mem p hp =>
    obtain ⟨y, hy, rfl⟩ := hp
    intro n
    rw [coeff_C_mul, coeff_X]
    split
    · subst n; simpa using hs hy
    · rw [mul_zero]
      exact zero_mem _
  | algebraMap a =>
    intro n
    rw [show algebraMap K F[X] a = C (algebraMap K F a) from rfl, coeff_C]
    split
    · subst n
      rw [pow_zero]
      exact ⟨a, by simp [Algebra.smul_def]⟩
    · exact zero_mem _
  | add _ _ _ _ h g => intro n; rw [coeff_add]; exact add_mem (h n) (g n)
  | mul _ _ _ _ h g =>
    intro n
    rw [coeff_mul]
    refine sum_mem fun i hi => ?_
    rw [← Finset.mem_antidiagonal.mp hi, pow_add]
    exact Submodule.mul_mem_mul (h _) (g _)

public theorem saturation [CharZero K] [Algebra.EssFiniteType K F] {s : Set F}
    (hs : s.Finite) :
    ∃ W : Submodule K F, W.FG ∧ ∀ (n : ℕ) (x : F),
      (∀ V : ValuationSubring F, (∀ a, algebraMap K F a ∈ V) →
        ∃ y ∈ s, ∃ z ∈ V, x = y^n*z) →
      x ∈ W^(n+1) := by
  let R := Algebra.adjoin K ((fun y => C y * X) '' s)
  let S := integralClosure R F[X]
  have : Module.Finite R S := finite_normalization R
    (Subalgebra.fg_def.mpr ⟨_, hs.image _, rfl⟩)
  obtain ⟨m, p, hp⟩ := Module.Finite.exists_fin (R := R) (M := S)
  let W := Submodule.span K (insert 1 (s ∪ ⋃ i, Set.range (p i).val.coeff))
  have one : 1 ≤ W := Submodule.one_le.mpr (Submodule.subset_span (Or.inl rfl))
  refine ⟨W, Submodule.fg_span ((hs.union (Set.finite_iUnion fun i =>
    finite_range_coeff _)).insert 1), ?_⟩
  intro n x h
  let q : S := ⟨_, cone_mem s n x h⟩
  obtain ⟨a, he⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp
    (show q ∈ Submodule.span R (Set.range p) by rw [hp]; trivial)
  have eq : C x * X^n = ∑ i, (a i).val * (p i).val :=
    (congrArg S.val he.symm).trans (map_sum ..)
  have sub : s ⊆ W := fun _ hy => Submodule.subset_span (Or.inr (Or.inl hy))
  rw [show x = (C x * X^n).coeff n by simp, eq, finsetSum_coeff]
  refine sum_mem fun i _ => ?_
  rw [coeff_mul, pow_succ]
  refine sum_mem fun j hj => Submodule.mul_mem_mul ?_ ?_
  · have le : j.1 ≤ n := Nat.le.intro (Finset.mem_antidiagonal.mp hj)
    exact (pow_le_pow_right₀ one le) (coeff_mem sub _ (a i).property _)
  · exact Submodule.subset_span (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨i, _, rfl⟩)))

end OAI.NumberTheory.Vojta.Geometry.Volume
