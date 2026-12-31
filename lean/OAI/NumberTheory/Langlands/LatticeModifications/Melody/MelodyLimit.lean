module

public import OAI.NumberTheory.Langlands.LatticeModifications.Melody.Interlude
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Melody duos through limits
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Melody


open Filter Set Topology

variable {I : Type*} {l : Filter I}
  {m n : I → Melody} {f g : Melody}
  {h : ℝ}

lemma continuous (f : Melody) : Continuous f.tune :=
  intervalIntegral.continuous_primitive (fun _ _ => f.mono.intervalIntegrable) _

lemma eventually_close
    (hm : ∀ t ≤ h, Tendsto (fun i => (m i).tune t) l (𝓝 (f.tune t))) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in l, ∀ t ≤ h, |(m i).tune t - f.tune t| ≤ ε := by
  suffices u : ∀ᶠ i in l, ∀ t ∈ Icc 0 h, |(m i).tune t - f.tune t| ≤ ε by
    filter_upwards [u] with i u t ht
    rcases le_total t 0 with hn|hn
    · simpa [tune_nonpos _ hn] using he.le
    exact u t ⟨hn, ht⟩
  refine (isCompact_Icc (a := 0) (b := h)).induction_on ?_ ?_ ?_ ?_
  · simp
  · exact fun _ _ sub h => Eventually.mono h (fun _ g t ht => g t (sub ht))
  · intro _ _ hs ht
    filter_upwards [hs, ht] with i hs ht t h
    exact h.elim (hs t) (ht t)
  intro t ht
  let F x := f.tune (min x h)
  have hc : Continuous F := f.continuous.comp (continuous_id.min continuous_const)
  obtain ⟨a, b, ha, hb, r⟩ := exists_Icc_mem_subset_of_mem_nhds
    ((hc.tendsto t) (Metric.ball_mem_nhds (F t) (show 0 < ε/3 by linarith)))
  have hab := ha.1.trans ha.2
  have ra := abs_lt.mp (Metric.mem_ball.mp (r (left_mem_Icc.mpr hab)))
  have rb := abs_lt.mp (Metric.mem_ball.mp (r (right_mem_Icc.mpr hab)))
  have e : ∀ᶠ i in l, |(m i).tune (min a h) - F a| < ε/3 :=
    (Metric.tendsto_nhds.mp (hm _ (min_le_right ..))) _ (by linarith)
  have e' : ∀ᶠ i in l, |(m i).tune (min b h) - F b| < ε/3 :=
    (Metric.tendsto_nhds.mp (hm _ (min_le_right ..))) _ (by linarith)
  refine ⟨_, inter_mem (mem_nhdsWithin_of_mem_nhds hb) self_mem_nhdsWithin, ?_⟩
  filter_upwards [e, e'] with i hi hi' y hy
  have ay : min a h ≤ y := (min_le_left ..).trans hy.1.1
  have yb : y ≤ min b h := le_min hy.1.2 hy.2.2
  unfold F at *
  rw [abs_le]
  constructor <;> linarith [abs_lt.mp hi, abs_lt.mp hi', (m i).tune_mono ay, (m i).tune_mono yb,
    f.tune_mono ay, f.tune_mono yb]

lemma tendsto_duo (hh : 0 ≤ h)
    (hm : ∀ t ≤ h, Tendsto (fun i => (m i).tune t) l (𝓝 (f.tune t)))
    (hn : ∀ t ≤ h, Tendsto (fun i => (n i).tune t) l (𝓝 (g.tune t)))
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ᶠ i in l, (n i).pitch h ≤ B) :
    Tendsto (fun i => (m i).duo (n i) h) l (𝓝 (f.duo g h)) := by
  refine Metric.tendsto_nhds.mpr (fun ε he => ?_)
  let C := B + f.pitch h + 1
  have c : 0 < C := by unfold C; linarith [f.nonneg h]
  filter_upwards [eventually_close hm (div_pos he c), eventually_close hn (div_pos he c), hb]
    with i hi hk hb
  rw [Real.dist_eq]
  calc
    _ ≤ |(m i).duo (n i) h - f.duo (n i) h| + |f.duo (n i) h - f.duo g h| := abs_sub_le ..
    _ ≤ (n i).pitch h*(ε/C) + f.pitch h*(ε/C) := by
          refine add_le_add (duo_bound_abs _ hh le_rfl hi) ?_
          rw [duo_comm f, duo_comm f]
          exact duo_bound_abs _ hh le_rfl hk
    _ < C*(ε/C) := by
          rw [← add_mul]
          exact mul_lt_mul_of_pos_right (by unfold C; linarith) (div_pos he c)
    _ = ε := mul_div_cancel₀ _ c.ne'

end OAI.NumberTheory.Langlands.LatticeModifications.Melody
