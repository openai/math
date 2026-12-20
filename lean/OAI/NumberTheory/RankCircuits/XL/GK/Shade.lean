module

public import Mathlib.NumberTheory.Modular

public import OAI.NumberTheory.RankCircuits.XL.GK.Arc
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveWeak

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)

open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
open scoped Manifold
open UpperHalfPlane
open Real (pi)
open Metric

open Filter hiding pi
open scoped MatrixGroups LaurentSeries

private lemma high_bound {N : ℕ} [NeZero N] {f : ℍ → ℂ}
    (hf : Weak N 0 f) :
    ∃ C : ℝ, ∃ D : ℝ, 0 ≤ D ∧
      ∀ τ : ℍ, 1/2 ≤ τ.im → ‖f τ‖ ≤ Real.exp (C+D*τ.im) := by
  let s := expansion N f
  have rep : LaurentSeries.Represents s 1 s.sumAt := by
    intro z hz hw
    obtain ⟨τ,rfl⟩ := pre_q (N:=N) hz hw
    rw [(hf.hasSum τ).sumAt]; exact hf.hasSum τ
  obtain ⟨g,hg,e,_⟩ := rep.normal
  let r := Real.exp (-(2*pi*(1/2))/N)
  have np := level_pos N
  have pp := Real.pi_pos
  have rp : r < 1 := Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) np)
  obtain ⟨C,hc⟩ := (isCompact_closedBall (0:ℂ) r).exists_bound_of_continuousOn
    (hg.continuousOn.mono (closedBall_subset_ball rp))
  let d := -2*pi*s.order / N
  refine ⟨C,|d|,abs_nonneg d, fun τ ht => ?_⟩

  have L : ‖q N τ‖ = Real.exp (-(2*pi*τ.im)/N) := by
    rw [q,Function.Periodic.norm_qParam,neg_mul,neg_mul]; rfl
  have hL : q N τ ∈ closedBall (0:ℂ) r := by
    rw [mem_closedBall,dist_zero_right,L]
    unfold r
    gcongr
  rw [← (hf.hasSum τ).sumAt,e (q_mem N τ)]
  dsimp only
  have eint (b : ℝ) (n : ℤ) : Real.exp (n*b) = Real.exp b ^ n := by
    exact_mod_cast Complex.exp_int_mul (b:ℂ) n
  rw [norm_mul,norm_zpow,L,← eint,add_comm,Real.exp_add]
  refine mul_le_mul ?_ ((hc _ hL).trans (by linarith [Real.add_one_le_exp C]))
    (norm_nonneg _) (Real.exp_pos _).le
  rw [Real.exp_le_exp]
  exact le_trans (show _ ≤ d*τ.im by unfold d; exact le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right (le_abs_self d) τ.im_pos.le)

private lemma height_bound (g : SL(2, ℤ)) (τ : ℍ) (ht : τ.im ≤ 1) :
    (g • τ).im ≤ 1 / τ.im := by
  have ht' := τ.im_pos
  rw [ModularGroup.im_smul_eq_div_normSq,
    div_le_div_iff₀ (Complex.normSq_pos.mpr (denom_ne_zero _ _)) ht',one_mul,← sq]
  have sqi {i : ℤ} (h : i ≠ 0) : (1:ℝ) ≤ (i:ℝ)^2 := by
    have : (1:ℤ) ≤ i^2 := by rcases lt_or_gt_of_ne h with h|h <;> nlinarith
    exact_mod_cast this
  by_cases z : g 1 0 = 0
  · have ne : g 1 1 ≠ 0 := by
      intro h
      exact denom_ne_zero g τ (by rw [ModularGroup.denom_apply,z,h]; simp)
    rw [ModularGroup.denom_apply,z,Int.cast_zero,zero_mul,zero_add]
    simp
    nlinarith [sqi ne]
  · apply le_trans _ (c_mul_im_sq_le_normSq_denom g τ)
    rw [mul_pow]
    exact le_mul_of_one_le_left (sq_nonneg _) (sqi z)

lemma shade {b : ℕ} [NeZero b] {f : ℍ → ℂ}
    (hf : Weak b 0 f) :
    ∀ᶠ N : ℕ in atTop, ∀ τ : ℍ, τ.im = 1/N^5 → ‖f τ‖ ≤ Real.exp ((N:ℝ)^6) := by
  have h : ∀ᶠ N : ℕ in atTop, ∀ α : Deck b, ∀ τ : ℍ, 1/2 ≤ τ.im → τ.im ≤ N^5 →
      ‖act 0 α f τ‖ ≤ Real.exp ((N:ℝ)^6) := by
    refine eventually_all.mpr fun α => ?_
    obtain ⟨C,D,hD,h⟩ := high_bound (hf.acted α)
    filter_upwards [eventually_ge_atTop 1,
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (|C|+D))]
      with N hn hN τ ht hi
    refine (h τ ht).trans (Real.exp_le_exp.mpr ?_)
    calc
      _ ≤ |C| * N^5 + D*N^5 := by
          gcongr
          exact (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _)
            (one_le_pow₀ (by exact_mod_cast hn)))
      _ ≤ _ := by
          rw [← add_mul,pow_succ' (N:ℝ) 5]
          gcongr
  filter_upwards [eventually_ge_atTop 1,h] with N hn h τ ht
  obtain ⟨g,hg⟩ := ModularGroup.exists_one_half_le_im_smul τ

  have hub := height_bound g τ (by
    rw [ht]
    exact one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ (by exact_mod_cast hn)) |>.trans
      (by norm_num))
  rw [ht,one_div_one_div] at hub
  specialize h (OAI.NumberTheory.Transcendence.MixedTate.Modular.red b g⁻¹) _ hg hub
  rwa [hf.act_red,slash_weight_zero,inv_smul_smul] at h

end OAI.NumberTheory.RankCircuits.XL.GK
