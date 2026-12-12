module

public import Mathlib.NumberTheory.Padics.Complex
public import OAI.NumberTheory.Transcendence.Basic
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# p-adic rounding

The algebraic integers of house ≤3 are dense in each completed local unit ball.
This is useful in controlling heights without passing explicitly to the
(possibly large) number field of definition.
-/

public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Transport.SmallPoly

open Polynomial Filter Topology

variable {p : ℕ} [Fact p.Prime]

private lemma small_deriv [Algebra qbar ℂ_[p]]
    {ε : ℝ} (he : 0 ≤ ε) (F : qbar[X]) (x : ℂ_[p])
    (h : ∀ y : qbar, eval y F = 0 → ε ≤ ‖x - algebraMap qbar ℂ_[p] y‖) :
    ε * ‖aeval x (derivative F)‖ ≤ ‖aeval x F‖ := by
  induction (IsAlgClosed.splits F) using Submonoid.closure_induction with
  | mem f hf =>
    rcases hf with ⟨a,rfl⟩ | ⟨a,rfl⟩
    · simp
    · simpa using h (-a) (by simp)
  | one => simp
  | mul f g _ _ hf hg =>
    rw [derivative_mul, map_add, map_mul, map_mul, map_mul]
    apply le_trans (mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_add_le_max ..) he)
    rw [norm_mul, norm_mul, norm_mul, mul_max_of_nonneg _ _ he, max_le_iff]
    constructor
    · rw [← mul_assoc]
      gcongr
      exact hf fun y hy => h y (by simp [hy])
    · rw [mul_left_comm]
      gcongr
      exact hg fun y hy => h y (by simp [hy])

private lemma dominates (f : ℤ[X]) :
    ∃ n : ℕ, ∀ z : ℂ, 3 ≤ ‖z‖ → ‖aeval z f‖ < ‖z‖ ^ n := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨m,hm⟩ := hf
    obtain ⟨n,hn⟩ := hg
    refine ⟨max m n + 1, fun z hz => ?_⟩
    have hu : 1 ≤ ‖z‖ := by linarith
    rw [map_add, pow_succ]
    have hm' := (hm z hz).trans_le (pow_le_pow_right₀ hu (le_max_left m n))
    have hn' := (hn z hz).trans_le (pow_le_pow_right₀ hu (le_max_right m n))
    nlinarith [norm_add_le (aeval z f) (aeval z g), norm_nonneg (aeval z f)]
  | monomial n a =>
    obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt ‖(a : ℂ)‖ (by norm_num : (1:ℝ) < 3)
    refine ⟨m+n, fun z hz => ?_⟩
    rw [aeval_monomial, norm_mul, norm_pow, pow_add]
    have hu : 0 < ‖z‖ := by linarith
    gcongr
    exact hm.trans_le (pow_le_pow_left₀ (by positivity) hz _)

private def Good (y : qbar) : Prop := IsIntegral ℤ y ∧ ∀ σ : qbar →+* ℂ, ‖σ y‖ ≤ 3

private def pair (R : Type*) [CommRing R] [Algebra R ℂ_[p]] (x : ℂ_[p]) :
    R[X] →+ (ℂ_[p] × ℂ_[p]) where
  toFun f := (aeval x f, aeval x (derivative f))
  map_add' := by simp
  map_zero' := by simp

private def cone (p : ℕ) [Fact p.Prime] (ε : ℝ) : Set (ℂ_[p] × ℂ_[p]) :=
  {u | ε * ‖u.2‖ ≤ ‖u.1‖}

private lemma force_pair [Algebra qbar ℂ_[p]] (x : ℂ_[p]) (ε : ℝ) (he : 0 < ε)
    (h : ∀ y : qbar, Good y → ε ≤ ‖x - algebraMap qbar ℂ_[p] y‖)
    (f : ℤ[X]) : ∀ᶠ n : ℕ in atTop, pair ℤ x (X^n + f) ∈ cone p ε := by
  obtain ⟨m,hm⟩ := dominates f
  filter_upwards [eventually_ge_atTop m, eventually_gt_atTop f.natDegree] with n hmn hfn
  let F := X^n + f
  change ε * ‖aeval x (derivative F)‖ ≤ ‖aeval x F‖
  rw [← aeval_map_algebraMap qbar, ← aeval_map_algebraMap qbar x F, ← derivative_map]
  refine small_deriv he.le _ x ?_
  intro y hy
  rw [eval_map_algebraMap] at hy
  refine h y ⟨⟨F, (monic_X_pow n).add_of_left ?_, hy⟩, fun σ => ?_⟩
  · rw [degree_X_pow]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hfn)
  · by_contra! hlarge
    apply ((hm (σ y) hlarge.le).trans_le (pow_le_pow_right₀ (by linarith) hmn)).ne
    have hz : aeval (σ y) (X^n + f) = 0 := (aeval_algHom_apply σ.toIntAlgHom y F).trans
      (by rw [hy,map_zero])
    rw [map_add, map_pow, aeval_X, add_comm, add_eq_zero_iff_eq_neg] at hz
    rw [hz, norm_neg, norm_pow]

private lemma compact_pair (x : ℂ_[p]) (hx : ‖x‖ ≤ 1) (hi : IsIntegral ℚ_[p] x) :
    ∃ b φ, StrictMono φ ∧ Tendsto (fun n : ℕ => pair ℤ x (X^(φ n : ℕ))) atTop (𝓝 b) := by
  let K := IntermediateField.adjoin ℚ_[p] {x}
  have : FiniteDimensional ℚ_[p] K := IntermediateField.adjoin.finiteDimensional hi
  have := FiniteDimensional.proper ℚ_[p] K
  let S := (Subtype.val : K → ℂ_[p]) '' Metric.closedBall 0 1
  have hS : IsCompact S := (isCompact_closedBall ..).image continuous_subtype_val
  have hs (z : ℂ_[p]) (hz : z ∈ K) (hb : ‖z‖ ≤ 1) : z ∈ S := by
    refine ⟨⟨z,hz⟩, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hb
  have hxK : x ∈ K := IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  have hpow (n : ℕ) : ‖x ^ n‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (by positivity) hx
  suffices hs' : ∀ n : ℕ, pair ℤ x (X^n) ∈ S ×ˢ S by
    obtain ⟨b,_,φ,hφ,ht⟩ := (hS.prod hS).tendsto_subseq hs'
    exact ⟨b,φ,hφ,ht⟩
  intro n
  simp only [pair, AddMonoidHom.coe_mk, ZeroHom.coe_mk, derivative_X_pow, map_mul, map_pow, aeval_X,
    map_natCast]
  refine ⟨hs _ (pow_mem hxK _) (hpow _), hs _ (mul_mem (natCast_mem _ _) (pow_mem hxK _)) ?_⟩
  rw [norm_mul]
  exact (mul_le_of_le_one_left (by positivity) (IsUltrametricDist.norm_natCast_le_one ..)).trans (hpow _)

private lemma pair_map {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R ℂ_[p]] [Algebra S ℂ_[p]] [Algebra R S] [IsScalarTower R S ℂ_[p]]
    (x : ℂ_[p]) (f : R[X]) :
    pair S x (f.map (algebraMap R S)) = pair R x f :=
  Prod.ext (aeval_map_algebraMap ..) (by
    change aeval x (derivative _) = aeval x (derivative f)
    rw [derivative_map, aeval_map_algebraMap])

private lemma pair_dense (x : ℂ_[p]) (f : ℚ_[p][X]) :
    pair ℚ_[p] x f ∈ (pair ℚ x).range.topologicalClosure := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add]
    exact add_mem hf hg
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    have hc : Continuous (fun b : ℚ_[p] => pair ℚ_[p] x (C b * X^n)) := by
      simp only [pair, AddMonoidHom.coe_mk, ZeroHom.coe_mk, derivative_C_mul, map_mul, aeval_C]
      fun_prop
    refine (Padic.denseRange_ratCast p).induction_on a ?_ ?_
    · exact (pair ℚ x).range.isClosed_topologicalClosure.preimage hc
    · intro r
      apply (pair ℚ x).range.le_topologicalClosure
      refine ⟨C r * X^n, ?_⟩
      rw [← pair_map (S := ℚ_[p]), Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
      rfl

private lemma approx [Algebra qbar ℂ_[p]] (x : ℂ_[p]) (hx : ‖x‖ ≤ 1) (hi : IsIntegral ℚ_[p] x)
    (ε : ℝ) (he : 0 < ε) :
    ∃ y : qbar, Good y ∧ ‖x - algebraMap qbar ℂ_[p] y‖ < ε := by
  by_contra! hn
  obtain ⟨b,φ,hφ,ht⟩ := compact_pair x hx hi
  have hc : IsClosed (cone p ε) := isClosed_le (by fun_prop) (by fun_prop)
  -- closed condition on *all* polynomials, by adding a power and passing to a limit twice
  have h1 (f : ℤ[X]) : b + pair ℤ x f ∈ cone p ε := by
    apply hc.mem_of_tendsto (ht.add tendsto_const_nhds)
    filter_upwards [hφ.tendsto_atTop.eventually (force_pair x ε he hn f)] with n hn
    rwa [← map_add]
  have h2 (f : ℤ[X]) : pair ℤ x f ∈ cone p ε := by
    rw [← add_sub_cancel b (pair ℤ x f)]
    apply hc.mem_of_tendsto (tendsto_const_nhds.add (tendsto_const_nhds.sub ht))
    filter_upwards with n
    rw [← map_sub]
    apply h1
  have h3 : (pair ℚ x).range.carrier ⊆ cone p ε := by
    rintro _ ⟨f,rfl⟩
    obtain ⟨a,ha,hm⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) f

    have h := h2 (IsLocalization.integerNormalization (nonZeroDivisors ℤ) f)
    rw [← pair_map (S := ℚ), hm, map_zsmul] at h
    change ε * ‖a • (pair ℚ x f).2‖ ≤ ‖a • (pair ℚ x f).1‖ at h
    rw [zsmul_eq_mul, zsmul_eq_mul, norm_mul, norm_mul, mul_left_comm] at h
    exact le_of_mul_le_mul_left h (norm_pos_iff.mpr (Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero ha)))
  -- extend and test at the minimal polynomial
  have h := closure_minimal h3 hc (pair_dense x (minpoly ℚ_[p] x))
  change ε * ‖aeval x (derivative (minpoly ℚ_[p] x))‖ ≤ ‖aeval x (minpoly ℚ_[p] x)‖ at h
  rw [minpoly.aeval, norm_zero] at h
  exact h.not_gt (mul_pos he (norm_pos_iff.mpr
    ((minpoly.irreducible hi).separable.aeval_derivative_ne_zero (minpoly.aeval ..))))

/-- Approximation by algebraic integers of bounded house. -/
lemma round_padic (ρ : qbar →+* ℂ_[p]) (x : ℂ_[p]) (hx : ‖x‖ ≤ 1)
    (ε : ℝ) (he : 0 < ε) :
    ∃ z : qbar, ‖ρ z - x‖ ≤ ε ∧ IsIntegral ℤ z ∧
      ∀ σ : qbar →+* ℂ, ‖σ z‖ ≤ 3 := by
  let := ρ.toAlgebra
  obtain ⟨y,hy⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt x
    (show 0 < min 1 ε by positivity)
  rw [dist_comm, dist_eq_norm, lt_min_iff] at hy
  have hy1 : ‖(y : ℂ_[p])‖ ≤ 1 := by
    rw [← sub_add_cancel (y : ℂ_[p]) x]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hy.1.le hx)
  have hi : IsIntegral ℚ_[p] (y : ℂ_[p]) := IsIntegral.map
    (IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p])
    (Algebra.IsIntegral.isIntegral y)
  obtain ⟨z,hg,hz⟩ := approx _ hy1 hi _ he
  refine ⟨z, ?_, hg⟩
  rw [norm_sub_rev] at hz
  rw [← sub_add_sub_cancel (ρ z) (y : ℂ_[p]) x]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hz.le hy.2.le)

end OAI.NumberTheory.Transcendence.Exponential.Transport.SmallPoly
