module

public import OAI.NumberTheory.Transcendence.Modularity.Classicality.Spec
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Series

/-!
# Small growth forces cuspidality
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open UpperHalfPlane ModularForm MixedTate.Modular Filter Function.Periodic CongruenceSubgroup ModularGroup
open scoped MatrixGroups

namespace Classicality

variable {a : ℕ → ℂ}
variable (a0 : a 0 = 0) (h : a =o[atTop] (fun n : ℕ => (n : ℝ)))
include a0 h

private theorem estimate {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ,
      Summable (fun n : ℕ => a n * qParam 1 z ^ n) ∧
      ‖series a z‖ ≤ (C + ε / z.im) / z.im := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.bound he)
  let C := ∑ n ∈ Finset.range N, ‖a n‖
  have hc : 0 ≤ C := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have growth (n) : ‖a n‖ ≤ C + ε * n := by
    rcases lt_or_ge n N with hlt|hle
    · exact (Finset.single_le_sum (f := (fun n => ‖a n‖)) (fun _ _ => norm_nonneg _)
        (Finset.mem_range.mpr hlt)).trans (le_add_of_nonneg_right (by positivity))
    · simpa using (hN n hle).trans (le_add_of_nonneg_left hc)
  refine ⟨C,hc,fun z => ?_⟩
  have hy := z.im_pos
  let r := Real.exp (-z.im)
  have rp : 0 ≤ r := (Real.exp_pos _).le
  have rl : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hy)
  let u := C + ε / z.im
  have hu : 0 ≤ u := by unfold u; positivity
  let g (n : ℕ) := if n = 0 then 0 else u * r^n
  have bound (n) : ‖a n * qParam 1 z ^ n‖ ≤ g n := by
    unfold g
    split
    · subst n; simp [a0]
    have q : ‖qParam 1 z‖ ≤ r*r := by
      rw [norm_qParam]
      unfold r
      rw [← Real.exp_add, Real.exp_le_exp, div_one]
      change -2 * Real.pi * z.im ≤ _
      nlinarith [Real.two_le_pi]
    rw [norm_mul, norm_pow]
    refine (mul_le_mul (growth n) (pow_le_pow_left₀ (norm_nonneg _) q n)
      (by positivity) (by positivity)).trans ?_
    rw [mul_pow, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [add_mul, mul_assoc ε, show r^n = _ from (Real.exp_nat_mul ..).symm]
    apply add_le_add
    · exact mul_le_of_le_one_right hc (Real.exp_le_one_iff.mpr (by nlinarith))
    · rw [mul_neg, Real.exp_neg, ← div_eq_mul_inv, ← mul_div_assoc, div_le_div_iff₀ (Real.exp_pos _) hy,
        mul_assoc]
      exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans
        (Real.add_one_le_exp _)) he.le
  have sum : HasSum g (u * ((1-r)⁻¹ * r)) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [g, pow_succ] using (((hasSum_geometric_of_lt_one rp rl).mul_right r).mul_left u)
  refine ⟨sum.summable.of_norm_bounded bound, ?_⟩
  refine (tsum_of_norm_bounded sum bound).trans ?_
  rw [div_eq_mul_inv _ z.im]
  apply mul_le_mul_of_nonneg_left _ hu
  rw [← div_eq_inv_mul, ← one_div, div_le_div_iff₀ (by linarith) hy]
  unfold r
  rw [Real.exp_neg]
  field_simp
  linarith [Real.add_one_le_exp z.im]

theorem series_expansion : HasQ 1 (series a) a :=
  fun z => ((estimate a0 h one_pos).choose_spec.2 z).1.hasSum

local notation "SLZ" => SL(2, ℤ)

omit a0 h in
private theorem denom_bd (γ : SLZ) :
    ∃ B : ℝ, 0 < B ∧ ∀ z : ℍ, |z.re| ≤ z.im → 1 ≤ z.im →
      ‖denom γ z‖ ≤ B * z.im := by
  let g : GL (Fin 2) ℝ := γ
  let c := ‖(g 1 0 : ℂ)‖
  let d := ‖(g 1 1 : ℂ)‖
  have hc : 0 ≤ c := norm_nonneg _
  have hd : 0 ≤ d := norm_nonneg _
  refine ⟨2*c+d+1, by positivity, fun z hz hy => (norm_add_le _ _).trans ?_⟩
  rw [norm_mul]
  change c * ‖(z:ℂ)‖ + d ≤ _
  have hz' : ‖(z:ℂ)‖ ≤ z.im + z.im :=
    (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add hz (abs_of_pos z.im_pos).le)
  nlinarith

local notation "κ" => (2 : ℤ)

private theorem slash_bd (γ : SLZ) {ε : ℝ} (he : 0 < ε) :
    ∃ Y : ℝ, ∀ z : ℍ, |z.re| ≤ z.im → Y ≤ z.im →
      ‖(series a ∣[κ] γ) z‖ < ε := by
  obtain ⟨B,hB,Bd⟩ := denom_bd γ
  let δ := ε / 2 / B^2
  have d : 0 < δ := by unfold δ; positivity
  obtain ⟨C,hC,bd⟩ := estimate a0 h d
  refine ⟨1 + 2*C/ε, fun z hz hy => ?_⟩
  have zp := z.im_pos
  have z1 : 1 ≤ z.im := (le_add_of_nonneg_right (by positivity)).trans hy
  have small : C/z.im < ε/2 := by
    rw [div_lt_div_iff₀ zp (by norm_num)]
    have hy' : 2*C/ε < z.im := by linarith
    rw [div_lt_iff₀ he] at hy'
    linarith
  let J := ‖denom γ z‖
  have jp : 0 < J := norm_pos_iff.mpr (denom_ne_zero _ _)
  have e : (γ • z).im = z.im / J^2 := by
    simpa [← Complex.sq_norm] using ModularGroup.im_smul_eq_div_normSq γ z
  rw [SL_slash_apply, norm_mul, norm_zpow, zpow_neg, zpow_ofNat]
  calc
    _ ≤ (C + δ / (γ • z).im) / (γ • z).im * (J^2)⁻¹ := by
        gcongr; exact (bd _).2
    _ = C/z.im + δ * (J/z.im)^2 := by rw [e]; field_simp
    _ < ε/2 + δ * B^2 := add_lt_add_of_lt_of_le small (by
        gcongr; exact (div_le_iff₀ zp).mpr (Bd _ hz z1))
    _ = ε := by unfold δ; field_simp; ring

theorem slash_tendsto (γ : SLZ) {N : ℕ} [NeZero N]
    (hg : InvAt κ (Gamma1 N) (series a)) :
    IsZeroAtImInfty (series a ∣[κ] γ) := by
  let f := series a ∣[κ] γ
  have hi : InvAt κ Γ(N) f := (hg.mono (gamma_le_gamma1 N)).slash_SL γ
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨Y,hY⟩ := slash_bd a0 h γ he
  filter_upwards [(show Tendsto im atImInfty atTop from tendsto_comap).eventually
    (eventually_ge_atTop (max Y N))] with z hz
  obtain ⟨n,hn⟩ := ModularGroup_T_zpow_mem_verticalStrip z (NeZero.pos N)
  have hN : T ^ ((N:ℤ)*n) ∈ Γ(N) := by simp [Gamma_mem, coe_T_zpow]
  have e : f (T ^ ((N:ℤ)*n) • z) = f z := by
    simpa [coe_T_zpow] using (slash_action_eq'_iff ..).mp (congrFun (hi _ hN) z)
  change dist (f z) _ < _
  rw [← e, dist_zero_right]
  exact hY _ (hn.1.trans ((le_of_max_le_right hz).trans hn.2)) ((le_of_max_le_left hz).trans hn.2)

end Classicality
end OAI.NumberTheory.Transcendence.Modularity
