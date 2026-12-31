module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Capsid
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Ink.InkZoom

/-!
# Estimates for torch masks
-/

open Real Filter Topology
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.TorchBounds
open Rates

@[expose] public noncomputable def ε (s : ℝ) := s ^ (-2:ℝ)

public structure Scale (θ u c s : ℝ) : Prop where
  hs : 1 ≤ s
  cap : 1 ≤ cap s
  he : ε s ∈ Set.Icc (0:ℝ) 1
  reach : 5 * cinderMesh s 0 ≤ c * ε s ^ 16 * Ink.resolution s 0
  margin (m : ℝ) (hm : s^5 ≤ m) :
    max (m * ε s) (1 / (Rates.cap s)^10) ≤ m * s ^ (-1.9:ℝ)
  charge (m : ℝ) (hm : s^5 ≤ m) {d : ℝ} (hd : 0 < d) :
    (u + 1) * d ≤ (θ/s * d) * (1/2) *
      ((m * ε s - 2 / (Rates.cap s)^10) -
        (ε s + 10 * (Ink.zoom s).soot)^2 * m / (2*(1-1/2)))

lemma small (c : ℝ) (hc : 0 < c) :
    ∀ᶠ s in atTop, 5 * s ^ (-50:ℝ) ≤ c * ε s ^ 16 := by
  have lim := tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 18)
  filter_upwards [eventually_gt_atTop 0, lim.eventually (ge_mem_nhds (show 0 < c/5 by positivity))]
    with s hs h
  unfold ε
  rw [← rpow_mul_natCast hs.le, show (-50:ℝ) = -18 + (-2) * (16:ℕ) by norm_num, rpow_add hs,
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

lemma error : ∀ᶠ s in atTop, (ε s + 10 * (Ink.zoom s).soot)^2 ≤ ε s / 4 := by
  have lim := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 7).comp
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.15 * (2:ℕ)))
  have el := tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 2)
  filter_upwards [eventually_gt_atTop 1, lim.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/10)),
    el.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/16))] with s hs h small
  have hp : 0 < s := by linarith
  have e : 10 * (Ink.zoom s).soot ≤ ε s := by
    rw [Micro.soot, Ink.zoom_lg hs, ← rpow_mul_natCast hp.le, ε, rpow_neg hp.le,
      ← one_div, le_div_iff₀ (by positivity)]
    have h' := (mul_le_mul_of_nonneg_right (show s ^ (2:ℝ) ≤
      (s ^ ((0.15:ℝ) * (2:ℕ))) ^ 7 by
        rw [← rpow_mul_natCast hp.le]; exact rpow_le_rpow_of_exponent_le hs.le (by norm_num))
      (exp_pos _).le).trans h
    linarith
  have ee : 0 < ε s := by unfold ε; positivity
  have hs : ε s ≤ 1/16 := small
  calc
    _ ≤ (ε s + ε s)^2 := by
      have : 0 < (Ink.zoom s).soot := exp_pos _
      gcongr
    _ ≤ _ := by linear_combination 4 * ε s * hs


public lemma cap_top : Tendsto cap atTop atTop :=
  tendsto_exp_atTop.comp (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.001))

public lemma body_top : Tendsto body atTop atTop :=
  tendsto_exp_atTop.comp (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.050))


public lemma eventual_scale {θ u c : ℝ} (hθ : 0 < θ) (hc : 0 < c) :
    ∀ᶠ s in atTop, Scale θ u c s := by
  filter_upwards [small c hc, error, eventually_ge_atTop 1, cap_top.eventually (eventually_ge_atTop 1),
    (tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).eventually (eventually_ge_atTop (8:ℝ)),
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).eventually (eventually_ge_atTop (4*(u+1)/θ))]
    with s sm err hs hcap h3 h2
  have hp : 0 < s := by linarith
  have ep : 0 ≤ ε s := by unfold ε; positivity
  have big m (hm : s^5 ≤ m) : s^3 ≤ m * ε s := by
    calc
      _ = s^5 * ε s := by
        rw [ε, ← rpow_natCast s 5, ← rpow_add hp, ← rpow_natCast s 3]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right hm ep
  have bound : 2/(cap s)^10 ≤ 2 := div_le_self (by norm_num) (one_le_pow₀ hcap)
  refine ⟨hs,hcap,⟨ep,rpow_le_one_of_one_le_of_nonpos hs (by norm_num)⟩,?_,?_,?_⟩
  · rw [cinderMesh, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right sm (Ink.resolution_pos ..).le
  · intro m hm
    have hm' : 0 ≤ m := (pow_nonneg hp.le _).trans hm
    have e := (div_le_self (show (0:ℝ) ≤ 1 by norm_num)
      (one_le_pow₀ (n := 10) hcap)).trans (le_trans (by norm_num : (1:ℝ) ≤ 8)
      (h3.trans (big m hm)))
    exact (max_le le_rfl e).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hs (by norm_num)) hm')
  · intro m hm d hd
    have hm' : 0 ≤ m := (pow_nonneg hp.le _).trans hm
    calc
      _ ≤ (θ/s * d) * (1/2) * (s^3 / 2) := by
        calc
          _ ≤ θ * s^2 / 4 * d := by
            linear_combination d/4 * (div_le_iff₀ hθ).mp h2
          _ = _ := by field_simp; norm_num
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linear_combination 3/4 * big m hm + bound + h3/4 + m * err

public lemma mesh_lim : Tendsto (fun s => cinderMesh s 0) atTop (𝓝[>] 0) := by
  have pos : ∀ᶠ s in atTop, 0 < cinderMesh s 0 := by
    filter_upwards [eventually_gt_atTop 0] with s hs
    exact mul_pos (by positivity) (Ink.resolution_pos ..)
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,pos⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_rpow_neg_atTop (show (0:ℝ) < 50 by norm_num)) (pos.mono fun _ => le_of_lt) ?_
  filter_upwards [eventually_ge_atTop 1] with s hs
  have hp : 0 < s := by linarith
  apply mul_le_of_le_one_right (by positivity)
  rw [← log_le_log_iff (Ink.resolution_pos ..) one_pos, log_one]
  linarith [Ink.log_resolution_high hs 0]

end OAI.NumberTheory.Langlands.LatticeModifications.Point.TorchBounds
