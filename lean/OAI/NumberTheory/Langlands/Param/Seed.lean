module

public import OAI.NumberTheory.Langlands.Param.Graph
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Seeding a graph on rational functions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

open Polynomial

variable {F S : Type} [NormedField F] [IsUltrametricDist F]
variable {R : Subalgebra F (S → F)}

namespace Uniform

omit [IsUltrametricDist F] in
theorem const_mem (R : Subalgebra F (S → F)) (a : F) : (fun _ => a) ∈ R :=
  R.algebraMap_mem a

private theorem norm_one_sub {a : F} (ha : ‖a‖ < 1) : ‖1 - a‖ = 1 := by
  have h : ‖-a‖ < ‖(1 : F)‖ := by simpa only [norm_neg, norm_one]
  rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne',
    max_eq_left h.le, norm_one]

theorem geom (h : Uniform R) {f : S → F} (hf : f ∈ R)
    {r} (hr : r < 1) (hb : ∀ x, ‖f x‖ ≤ r) :
    (1 - f)⁻¹ ∈ R := by
  apply h.closed
  intro ε he
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one he hr
  refine ⟨∑ i ∈ Finset.range n, f ^ i, R.sum_mem (fun i _ => R.pow_mem hf _), fun x => ?_⟩
  simp only [Pi.inv_apply, Pi.sub_apply, Pi.one_apply, Finset.sum_apply, Pi.pow_apply]
  have eq := norm_one_sub ((hb x).trans_lt hr)
  have nz := norm_ne_zero_iff.mp (eq.trans_ne one_ne_zero)
  rw [← mul_one ‖_‖, ← eq, ← norm_mul, sub_mul, inv_mul_cancel₀ nz,
    geom_sum_mul_neg, sub_sub_cancel, norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) (hb x) _).trans hn.le

end Uniform

private theorem poly_factor {K : Type} [Field K] (p : K[X]) (hp : p ≠ 0) :
    ∃ n : ℕ, ∃ a : K, ∃ q, a ≠ 0 ∧ p = X ^ n * (C a * (1 - X * q)) := by
  obtain ⟨p₁, h, nd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  simp only [map_zero, sub_zero, X_dvd_iff] at h nd
  let a := p₁.coeff 0
  obtain ⟨q, hq⟩ : X ∣ (1 - C a⁻¹ * p₁) := by
    rw [X_dvd_iff, coeff_sub, coeff_C_mul, inv_mul_cancel₀ nd, coeff_one_zero, sub_self]
  refine ⟨rootMultiplicity 0 p, a, q, nd, ?_⟩
  rw [← hq, sub_sub_cancel, ← mul_assoc (C a), ← C_mul, mul_inv_cancel₀ nd, C_1, one_mul]
  exact h

section

variable {k : Subfield F} (hk : ∀ a ∈ k, a ≠ 0 → ‖a‖ = 1)
include hk

private theorem eval_bound (q : k[X]) {t : F} (ht : ‖t‖ ≤ 1) : ‖aeval t q‖ ≤ 1 := by
  induction q using Polynomial.induction_on with
  | C a =>
    rw [aeval_C]
    by_cases z : (a : F) = 0
    · change ‖(a : F)‖ ≤ 1
      rw [z, norm_zero]; exact zero_le_one
    · exact (hk _ a.property z).le
  | add p q hp hq =>
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hp hq)
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ih).trans ht

private theorem eval_norm (p : k[X]) (hp : p ≠ 0) :
    ∃ n : ℕ, ∀ t : F, ‖t‖ < 1 → ‖aeval t p‖ = ‖t‖ ^ n := by
  obtain ⟨n, a, q, ha, rfl⟩ := poly_factor p hp
  refine ⟨n, fun t ht => ?_⟩
  simp only [map_mul, map_pow, aeval_C, aeval_X, map_sub, map_one, norm_mul, norm_pow]
  have : ‖t * aeval t q‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (eval_bound hk q ht.le)).trans_lt ht
  have hn : ‖algebraMap k F a‖ = 1 := hk _ a.property (fun h => ha (Subtype.ext h))
  rw [Uniform.norm_one_sub this, hn, mul_one, mul_one]

private theorem eval_injective (t : F) (ht : 0 < ‖t‖) (ht' : ‖t‖ < 1) :
    Function.Injective (aeval t : k[X] →ₐ[k] F) := by
  rw [injective_iff_map_eq_zero]
  intro p hz
  by_contra hp
  obtain ⟨n, hn⟩ := eval_norm hk p hp
  exact norm_ne_zero_iff.mp ((hn t ht').trans_ne (pow_pos ht n).ne') hz

variable {z : S → F}

omit hk [IsUltrametricDist F] in
private theorem eval_mem (hz : z ∈ R) (p : k[X]) :
    (fun x => aeval (z x) p) ∈ R := by
  induction p using Polynomial.induction_on with
  | C a => simpa only [aeval_C] using Uniform.const_mem R (algebraMap k F a)
  | add p q hp hq => simp only [map_add]; exact R.add_mem hp hq
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc]
    simpa only [map_mul, aeval_X] using! R.mul_mem ih hz

private theorem eval_inv_mem (u : Uniform R) (hz : z ∈ R) (hi : z⁻¹ ∈ R)
    {r} (hr : r < 1) (hb : ∀ x, ‖z x‖ ≤ r) (p : k[X]) (hp : p ≠ 0) :
    (fun x => (aeval (z x) p)⁻¹) ∈ R := by
  obtain ⟨n, a, q, _, rfl⟩ := poly_factor p hp
  simp only [map_mul, map_pow, aeval_C, aeval_X, map_sub, map_one, mul_inv, ← inv_pow]
  refine R.mul_mem (R.pow_mem hi n)
    (R.mul_mem (Uniform.const_mem R _) (u.geom (R.mul_mem hz (eval_mem hz q)) hr (fun x => ?_)))
  rw [norm_mul]
  have le := eval_bound hk q ((hb x).trans hr.le)
  exact (mul_le_of_le_one_right (norm_nonneg _) le).trans (hb x)

end

theorem seed (u : Uniform R)
    (k : Subfield F) (hk : ∀ a ∈ k, a ≠ 0 → ‖a‖ = 1)
    {t : F} (ht : 0 < ‖t‖) (ht' : ‖t‖ < 1)
    {z : S → F} (hz : z ∈ R) (hi : z⁻¹ ∈ R)
    {c : S → ℝ} (hc : Positive c) (hs : ∀ x, ‖z x‖ = ‖t‖ ^ c x) :
    ∃ G, Graph R c G ∧ (t, z) ∈ G ∧ ∀ a ∈ k, (a, fun _ => a) ∈ G := by
  let K := FractionRing k[X]
  obtain ⟨δ, hδ, hd⟩ := hc
  have cpos x := hδ.trans_le (hd x)
  have hzp x : 0 < ‖z x‖ := (hs x).symm ▸ Real.rpow_pos_of_pos ht _
  have hr : ‖t‖ ^ δ < 1 := Real.rpow_lt_one ht.le ht' hδ
  have hb x : ‖z x‖ ≤ ‖t‖ ^ δ := (hs x).trans_le
    (Real.rpow_le_rpow_of_exponent_ge ht ht'.le (hd x))
  have hz1 x := (hb x).trans_lt hr
  let i : K →+* F := IsFractionRing.lift (g := (aeval t : k[X] →ₐ[k] F).toRingHom)
    (eval_injective hk _ ht ht')
  let e (x) : K →+* F := IsFractionRing.lift (g := (aeval (z x) : k[X] →ₐ[k] F).toRingHom)
    (eval_injective hk _ (hzp x) (hz1 x))
  have il (p : k[X]) : i (algebraMap _ K p) = aeval t p :=
    IsFractionRing.lift_algebraMap _ _
  have el x (p : k[X]) : e x (algebraMap _ K p) = aeval (z x) p :=
    IsFractionRing.lift_algebraMap _ _
  have ha (v : K) : (fun x => e x v) ∈ R := by
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective k[X] v
    simp only [map_div₀, el]
    simp only [div_eq_mul_inv]
    exact R.mul_mem (eval_mem hz p) (eval_inv_mem hk u hz hi hr hb q
      (nonZeroDivisors.ne_zero hq))
  have hn (v : K) x : ‖e x v‖ = ‖i v‖ ^ c x := by
    have poly (p : k[X]) :
        ‖aeval (z x) p‖ = ‖aeval t p‖ ^ c x := by
      by_cases hp : p = 0
      · simp [hp, Real.zero_rpow (cpos x).ne']
      obtain ⟨n, h⟩ := eval_norm hk p hp
      rw [h _ (hz1 x), h _ ht', hs,
        ← Real.rpow_natCast_mul ht.le, ← Real.rpow_mul_natCast ht.le, mul_comm]
    obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective k[X] v
    simp only [map_div₀, il, el, norm_div, poly, Real.div_rpow (norm_nonneg _) (norm_nonneg _)]
  obtain ⟨G, hG, h⟩ := Graph.of_field ⟨δ, hδ, hd⟩ i e ha hn
  have poly (p : k[X]) := h (algebraMap _ K p)
  simp only [il, el] at poly
  refine ⟨G, hG, by simpa only [aeval_X] using poly X, fun a h => ?_⟩
  simpa only [aeval_C] using! poly (C ⟨a, h⟩)

end OAI.NumberTheory.Langlands.Param
