module

public import OAI.NumberTheory.Langlands.Search.Engine
import OAI.NumberTheory.Langlands.Search.WindowFacts
import OAI.NumberTheory.Langlands.Search.ScaleSmall

/-!
# Asymptotic slack for the engine

The payments are sized to the limiting lengths; show the tolerance always clears.
-/

namespace OAI.NumberTheory.Langlands.Search

open Filter Topology Real

private lemma spread {x y : ℝ} (h : x ≤ y) :
    (1 + x) * (y - x) ≤ exp y - exp x :=
  calc
    _ ≤ exp x * (exp (y-x) - 1) :=
      mul_le_mul (by linarith [add_one_le_exp x]) (by linarith [add_one_le_exp (y-x)])
        (by linarith) (exp_pos x).le
    _ = _ := by rw [mul_sub, ← exp_add, add_sub_cancel, mul_one]

variable {g n : ℕ}

private lemma edges {D : ℝ} (hD : 0 ≤ D) (k : Win g n) :
    scanLeft D k ≤ scanRight D k :=
  le_add_of_nonneg_right (mul_nonneg hD (pitch_pos ..).le)

private lemma pairwise_scan {D : ℝ} (hD : 0 ≤ D) :
    Pairwise (Function.onFun Disjoint
      (fun k : Win g n => Set.Ico (scanLeft D k) (scanRight D k))) := by
  have aux {i j} (h : offset g n i + pitch g n ≤ offset g n j) :
      Disjoint (Set.Ico (scanLeft D i) (scanRight D i))
               (Set.Ico (scanLeft D j) (scanRight D j)) := by
    have hh : scanRight D i ≤ scanLeft D j := by
      unfold scanRight scanLeft
      linarith [mul_le_mul_of_nonneg_left h hD]
    exact Set.disjoint_left.mpr fun _ hx hy => (hx.2.trans_le (hh.trans hy.1)).false
  intro i j h
  rcases offset_sep h with h | h
  · exact aux h
  · exact (aux h).symm

private lemma scan_spread {D : ℝ} (hD : 0 ≤ D) :
    D * ((1 - D) * (Fintype.card (Win g n) * pitch g n)) ≤
      ∑ k : Win g n, (exp (scanRight D k) - exp (scanLeft D k)) :=
  calc
    _ = ∑ _k : Win g n, (1 - D) * (D * pitch g n) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      refine Finset.sum_le_sum fun k _ => le_trans ?_ (spread (edges hD k))
      rw [scanRight, add_sub_cancel_left]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hD (pitch_pos ..).le)
      unfold scanLeft
      linarith [mul_nonneg hD (offset_pos k).le]

private lemma reserve_clear {W D b ε c : ℝ} (hW : 0 < W) (hD : 0 < D)
    (hb : 0 < b) (hc : 0 ≤ c) (he : ε ≤ 1)
    (hl : b + c + 2 * D / b < ε) :
    D - b ≤ -D ∧ ∀ w, W * (1 - c) ≤ w * b →
      W * (1 - ε) < w * (exp (-D) - exp (D - b)) := by
  have ht : 0 < 2 * D / b := by positivity
  have htv : 0 < 1 - 2 * D / b := by linarith
  have hbv : 0 < 1 - b := by linarith
  have hcv : 0 < 1 - c := by linarith
  have hdr : D - b ≤ -D := by
    rw [sub_pos, div_lt_iff₀ hb] at htv
    linarith
  refine ⟨hdr, fun w hw => ?_⟩
  have hw' : 0 < w := pos_of_mul_pos_left ((mul_pos hW hcv).trans_le hw) hb.le
  calc
    _ < W * (1 - c) * (1 - b) * (1 - 2 * D / b) := by
      rw [mul_assoc W, mul_assoc W]
      apply mul_lt_mul_of_pos_left _ hW
      calc
        _ < (1 - c - b) - 2 * D / b := by linarith
        _ ≤ (1 - c - b) * (1 - 2 * D / b) := by
          linarith [mul_nonneg (add_nonneg hc hb.le) ht.le]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hc hb.le]) htv.le
    _ ≤ w * b * (1 - b) * (1 - 2 * D / b) := by gcongr
    _ = w * ((1 - b) * (-D - (D - b))) := by field_simp; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
        (by linarith) (sub_nonneg_of_le hdr)).trans (spread hdr)) hw'.le)

namespace Setup

variable {I : Type} (d : Setup I) {W A C ℓ r : ℝ}

private lemma quota_loss (A : ℝ) (hC : 0 < C) :
    ∀ᶠ w in d.W.f,
      C / N (d.n w.2) + 1 / N (d.n w.2) + 2 * (A * (d.cfg w).δ) / (C / N (d.n w.2))
        < tolerance (d.n w.2) := by
  have hr : 0 < 1 - 1 / (100:ℝ) := by norm_num
  have t₁ := d.scale_small 0 hr
  have t₂ : Tendsto (fun w : d.Ω => (C + 1) / (N (d.n w.2) : ℝ) ^ (1 - 1 / (100:ℝ)))
      d.W.f (𝓝 0) := tendsto_const_nhds.div_atTop
    ((tendsto_rpow_atTop hr).comp (N_atTop'.comp d.W_n_top))
  filter_upwards [(t₂.add (t₁.const_mul (2*A/C))).eventually
    (gt_mem_nhds (a := (1:ℝ)) (by simp))] with w hw
  have hn := N_pos' (d.n w.2)
  rw [sub_eq_add_neg, rpow_add hn, rpow_one] at hw
  refine (div_lt_one (by unfold tolerance; positivity)).mp ?_
  refine lt_of_eq_of_lt ?_ hw
  unfold Cfg.δ tolerance
  field_simp

private lemma scan_share (A : ℝ) :
    Tendsto (fun w ↦ (1 - A * (d.cfg w).δ) *
      (Fintype.card (Win d.g (d.n w.2)) * pitch d.g (d.n w.2))) d.W.f (𝓝 1) := by
  have h (k : ℝ) : Tendsto (fun w : d.Ω ↦ 1 - k / B (d.n w.2)) d.W.f (𝓝 1) := by
    simpa only [sub_zero, Function.comp_apply] using (tendsto_const_nhds (x := 1)).sub
      ((tendsto_const_nhds (x := k)).div_atTop (B_atTop'.comp d.W_n_top))
  have t := ((tendsto_const_nhds (x := 1)).sub (d.delta_tendsto.const_mul A)).mul
    ((h 2).mul (h 1))
  simp only [mul_zero, sub_zero, mul_one] at t
  refine t.congr' ?_
  filter_upwards [(B_atTop.comp d.W_n_top).eventually (eventually_ge_atTop 2)] with w hw
  rw [win_card_mul_pitch d.g hw]

public theorem cruiseClear (hW : 0 < W) (hA : 0 < A) (hC : 0 < C) (hr : 0 < r) :
    ∀ᶠ w in d.W.f, CruiseClear (d.cfg w) W A (C / N (d.n w.2)) r := by
  filter_upwards [d.quota_loss A hC, (d.scan_share A).eventually
      (lt_mem_nhds (sub_lt_self _ hr))] with w hl hs
  have hD := mul_pos hA (d.cfg w).δ_pos
  have hN := N_pos' (d.n w.2)
  have he : tolerance (d.n w.2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast (show 1 ≤ _ from N_pos (d.n w.2))) (by norm_num)
  obtain ⟨hwidth, hreserve⟩ := reserve_clear hW hD (div_pos hC hN)
    (one_div_pos.mpr hN).le he hl
  refine ⟨hW,hA,hwidth,hreserve,edges hD.le,pairwise_scan hD.le,?_⟩
  have hy := (d.cfg w).y0_pos d.c_pos
  calc
    _ = W * (d.cfg w).y0 / A * (A * (d.cfg w).δ * (1-r)) := by
      rw [Cfg.v, ite_eq_left rfl]
      field_simp
    _ < _ := mul_lt_mul_of_pos_left
      ((mul_lt_mul_of_pos_left hs hD).trans_le (scan_spread hD.le)) (by positivity)

public theorem flightClear (hW : 0 < W) (hA : 0 < A) (hC : 0 < C)
    (hℓ : 0 < ℓ) (z : ℝ) (hr : 0 < r) :
    ∀ᶠ w in d.W.f, FlightClear (d.cfg w) W A (C / N (d.n w.2)) ℓ z r := by
  have hd := d.delta_tendsto.const_mul A
  rw [mul_zero] at hd
  have t := (hd.neg.rexp.sub (hd.sub_const ℓ).rexp).const_mul z
  simp only [zero_sub, neg_zero, exp_zero] at t
  have ht : W * (z * (1 - exp (-ℓ)) / W - r) < z * (1 - exp (-ℓ)) := by
    rw [mul_sub, mul_div_cancel₀ _ hW.ne']
    exact sub_lt_self _ (mul_pos hW hr)
  filter_upwards [d.cruiseClear hW hA hC hr, hd.eventually (gt_mem_nhds (half_pos hℓ)),
    t.eventually (lt_mem_nhds ht)] with w hc hw ht'
  exact ⟨hc, by linarith, ht'⟩

end Setup
end OAI.NumberTheory.Langlands.Search
