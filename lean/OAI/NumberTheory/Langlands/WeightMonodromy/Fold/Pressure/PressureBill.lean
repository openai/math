module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Pressure
public import OAI.NumberTheory.Langlands.Track

/-!
# Deficiency and recovery

For a score responding optimally to ramp references, an upper bound on
its clipped area bounds the deficiency at any threshold. In particular,
* the height of each level is at most the full error;
* at a chosen intermediate threshold, this level specializes close
  to the rectangle, up to substantial depth.

Compare P7 alignment tests. We work directly with raw HN optimality;
no need to lift ramps.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Pressure

open Filter MeasureTheory Real intervalIntegral
open scoped Topology

private lemma net_integral {f g : ℝ → ℝ}
    (hg : Antitone g) (hf : ∀ a b, f a - f b ≤ (b - a) * g a)
    {a b : ℝ} (hab : a ≤ b) :
    f a - f b ≤ ∫ t in a..b, g t := by
  have tend : Tendsto (fun ε => (∫ t in a..b, g t) + ε * (g a - g b))
      (𝓝[>] 0) (𝓝 (∫ t in a..b, g t)) := by
    simpa using ((tendsto_id'.mpr (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Set.Ioi 0))).mul_const
      (g a - g b)).const_add (∫ t in a..b, g t)
  refine ge_of_tendsto tend (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) => ?_)
  clear tend
  have step {a b} (hab : a ≤ b) (h : b - ε ≤ a) :
      f a - f b ≤ (∫ t in a..b, g t) + ε * (g a - g b) := by
    have h1 := integral_mono_on (μ := volume) (f := fun _ => g b)
      hab intervalIntegrable_const hg.intervalIntegrable (fun _ ht => hg ht.2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    linarith only [hf a b, h1, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hg hab))]
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / ε)
  rw [div_lt_iff₀ hε] at hn
  induction n generalizing b with
  | zero => push_cast at hn; linarith
  | succ n ih =>
    push_cast at hn
    by_cases h : b - ε ≤ a
    · exact step hab h
    have hb : b - ε ≤ b := by linarith
    rw [← integral_add_adjacent_intervals (b := b - ε)
      hg.intervalIntegrable hg.intervalIntegrable]
    linarith only [step hb le_rfl, ih (le_of_not_ge h) (by linarith)]

variable {V : Type} {n : V → ℝ} {R : AR n} {X : R.C}
  {b : Sb (R.gen X) → ℝ} {Q : Score (Sb (R.gen X))}

lemma Best.finite (h : Best R b Q) (t : ℝ) :
    (↑(R.d X (Q.ge t)).toReal : EReal) = R.d X (Q.ge t) := by
  refine EReal.coe_toReal (R.d_ne_top _ _) fun e => ?_
  simpa [bill, e] using h t ⊥

lemma Best.lower (h : Best R b Q) (hf : R.Flat) {s : ℝ} (hs : 0 ≤ s) :
    b ⊤ - draw Q ⊤ s ≤
      (R.d X (Q.ge s)).toReal + (b (Q.ge s) - s * rk (Q.ge s)) := by
  let f := fun t => (R.d X (Q.ge t)).toReal + (b (Q.ge t) - t * rk (Q.ge t))
  have eq (t) : bill R b t (Q.ge t) = (f t : EReal) := by
    rw [bill, show f t = _ + _ from rfl, EReal.coe_add, h.finite]
  have hf0 : b ⊤ ≤ f 0 := by
    have hh := h 0 ⊤
    rw [eq] at hh
    simpa [bill, hf.d_top] using hh
  have hg : Antitone (fun t => rk (Q.ge t)) := fun _ _ ht => rk_mono (Q.ge_antitone ht)

  change _ ≤ f s
  simp only [draw, inf_top_eq, sub_le_iff_le_add]
  refine hf0.trans (sub_le_iff_le_add'.mp (net_integral hg (fun a c => ?_) hs))
  have hh := h c (Q.ge a)
  rw [eq c, bill, ← h.finite a, ← EReal.coe_add, EReal.coe_le_coe_iff] at hh
  dsimp only [f]
  dsimp only [f] at hh
  linarith only [hh]

lemma area_scale (m T t : ℝ) {c : ℝ} (hc : c ≠ 0) :
    c * area m (T / c) (t / c) = area m T t := by
  unfold area
  by_cases h : T = 0
  · simp only [h, zero_div, mul_zero, div_zero, sub_zero]
    field_simp
  field_simp

variable {m T s c E : ℝ} {v : Bool → V}
  {z : (i : Bool) → Win.Track (R.win (v i) X)}

private lemma deficit {v : V} {z : Win.Track (R.win v X)}
    (hz : Win.Strict _ z m) {t H : ℝ} {y : Sb (R.win v X 0 H)}
    (hy : Built z m y) (U) (ht : 0 ≤ t) (ht' : t ≤ H) :
    gap (R.sp v U 0 t) (z 0 t) + area m H t ≤
      rk y - rk (y ⊓ R.sp v U 0 H) + t * rk U := by
  let f := (R.win v X).ch 0 t 0 H
  have le : f.pull y ≤ z 0 t :=
    (f.pull_mono hy.le).trans (hz.pull ht ht').le
  have ar : rk (f.pull y) = area m H t := hy.area ht ht'
  refine (add_le_add (gap_anti_right le _) le_rfl).trans ?_
  have h := f.gap_pull y (R.sp v U 0 H)
  have e : f.pull (R.sp v U 0 H) = R.sp v U 0 t := (R.sp_strict v U).pull ht ht'
  rw [e, gap, inf_comm, gap, ar] at h
  rw [gap, R.rk_sp, sub_zero, max_eq_left ht]
  linarith only [h]

private lemma budget (hz : ∀ i, Win.Strict _ (z i) m)
    {y : (i : Bool) → Sb (R.win (v i) X 0 (T / c))}
    (hy : ∀ i, Built (z i) m (y i))
    (hc : 0 < c) (U) (hs : 0 ≤ s) (hs' : s ≤ T) (i) :
    c / 2 * gap (R.sp (v i) U 0 (s / c)) (z i 0 (s / c)) + area m T s ≤
      localBill R y c ⊤ - localBill R y c U + s * rk U := by
  let g j := gap (R.sp (v j) U 0 (s / c)) (z j 0 (s / c))
  have h (j) :
      c * g j + area m T s ≤ c * rk (y j) -
        c * rk (y j ⊓ R.sp (v j) U 0 (T / c)) + s * rk U := by
    rw [← area_scale _ _ _ hc.ne', ← mul_add,
      show s * rk U = c * (s / c * rk U) by field_simp, ← mul_sub, ← mul_add]
    exact mul_le_mul_of_nonneg_left
      (deficit (hz j) (hy j) U (div_nonneg hs hc.le) (by gcongr)) hc.le
  change c / 2 * g i + _ ≤ _
  simp only [localBill, R.sp_top, inf_top_eq, Fintype.sum_bool]
  have nn (j) : 0 ≤ c * g j := mul_nonneg hc.le (gap_nonneg ..)
  cases i <;> linarith only [h true, h false, nn true, nn false]

private lemma dist_gap {v : V} {z : Win.Track (R.win v X)}
    (hz : Win.Strict _ z m) (hc : 0 < c) (hs : 0 ≤ s) (U) :
    c * dist (R.sp v U 0 (s / c)) (z 0 (s / c)) =
      4 * (c / 2 * gap (R.sp v U 0 (s / c)) (z 0 (s / c))) + s * (m - rk U) := by
  have ht := div_nonneg hs hc.le
  have e : rk (z 0 (s / c)) = (s / c - 0) * m := hz.len ht
  rw [dist_eq_rdist, rdist, gap, inf_comm, gap, e, R.rk_sp, sub_zero, max_eq_left ht]
  field_simp
  ring

/-- Extract the level at s. The full area bound controls its height
and its specialization error, up to depth s/c. -/
lemma Responds.recover (h : Responds z m T c Q)
    {S : R.Stationary} (hz : ∀ i, Win.Ticking (S.clock _ _) (z i) m)
    (hf : R.Flat) (hp : Pays m T Q ⊤ E) (hc : 0 < c)
    (hs : 0 < s) (hs' : 2 * s ≤ T) :
    ↑(-E) ≤ R.d X (Q.ge s) ∧ ∀ (i) ⦃t : ℝ⦄, 0 < t → t ≤ s / c →
    dist (R.sp (v i) (Q.ge s) 0 t) (z i 0 t) / t ≤ 10 * E / s + 3 * m * s / T := by
  obtain ⟨y, hy, best⟩ := h
  have hs'' : s ≤ T := by linarith
  have h0 := best.lower hf hs.le
  have hpay := hp hs.le hs''

  have bud := fun w h1 h2 i =>
    budget (fun j => (hz j).toStrict) hy hc (Q.ge s) (s := w) h1 h2 i
  have nn (w i) : 0 ≤ c / 2 *
      gap (R.sp (v i) (Q.ge s) 0 (w / c)) (z i 0 (w / c)) :=
    mul_nonneg (by positivity) (gap_nonneg ..)
  constructor
  · rw [← best.finite, EReal.coe_le_coe_iff]
    linarith only [h0, hpay, bud s hs.le hs'' true, nn s true]
  intro i t ht ht'
  apply ((S.ticking_sp ..).dist_le_twice (hz i) ht ht').trans
  rw [div_div_eq_mul_div, mul_comm _ c, dist_gap (hz i).toStrict hc hs.le,
    ← mul_div_assoc, div_le_iff₀ hs, add_mul, div_mul_cancel₀ _ hs.ne']
  have deg : (R.d X (Q.ge s)).toReal ≤ 0 := by
    rw [← EReal.coe_le_coe_iff, best.finite, EReal.coe_zero]
    exact hf.d_nonpos ..
  have harea :
      2 * (area m T (2 * s) - area m T s) =
        2 * s * m - 3 * m * s / T * s := by unfold area; ring
  linear_combination 10 * h0 + 10 * hpay + 10 * deg +
    8 * bud s hs.le hs'' i + 2 * bud (2 * s) (by positivity) hs' i +
    2 * nn (2 * s) i - harea

/-! ## Exact placements -/

private lemma sp_triangle (z : (i : Bool) → Win.Track (R.win (v i) X)) (U U' : Sb (R.gen X))
    (i) {t : ℝ} (ht : 0 < t) :
    dist (R.sp (v i) U 0 t) (z i 0 t) / t ≤
      dist U U' + dist (R.sp (v i) U' 0 t) (z i 0 t) / t := by
  refine (div_le_div_of_nonneg_right (dist_triangle _ (R.sp (v i) U' 0 t) _) ht.le).trans ?_
  rw [add_div]
  refine add_le_add ((div_le_iff₀ ht).mpr ((R.dist_sp ..).trans ?_)) le_rfl
  rw [sub_zero, max_eq_left ht.le, mul_comm]

/-- Calibration using the cut-error and movement estimates. -/
lemma climb (z : (i : Bool) → Win.Track (R.win (v i) X))
    (u : ℕ → Sb (R.gen X)) (d e : ℕ → ℝ)
    (hu : ∀ j, R.Approximable (u j))
    (hd : ∀ j, 0 < d j) (hd' : ∀ j, d (j+1) = 64 * d j)
    (he : ∀ j, 0 < e j) (he' : ∀ j, e (j+1) = e j / 4)
    (herr : ∀ j i t, 0 < t → t ≤ d j →
      dist (R.sp (v i) (u j) 0 t) (z i 0 t) / t ≤ e j / 4)
    (hgap : ∀ j, gap (u j) (u (j+1)) ≤ e (j+1) / 4) :
    ∃ U, dist (u 0) U ≤ e 0 ∧ ∀ i, R.Approaches (v i) U (z i) := by
  have eq (j) : e j = e 0 * (1/4) ^ j := by
    induction j with
    | zero => simp
    | succ j ih => rw [he', pow_succ, ih]; ring
  have hr : (1:ℝ)/4 < 1 := by norm_num
  have hl : Tendsto (fun j => e j / 4) atTop (𝓝 0) := by
    have t := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) hr).const_mul
      (e 0)).div_const 4
    rw [mul_zero, zero_div] at t
    exact t.congr (fun j => congrArg (· / 4) (eq j).symm)
  have hdlim : Tendsto d atTop atTop := by
    have dh (j) : 64^j * d 0 = d j := by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ', mul_assoc, ih, hd']
    exact ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 64)).atTop_mul_const
      (hd 0)).congr dh
  have step (j) : dist (u j) (u (j+1)) ≤ (3/4 * e 0) * (1/4)^j := by
    -- ranks agree closely, so one-sided movement controls both sides.
    have pos := hd j
    have le : d j ≤ d (j+1) := by rw [hd']; linarith
    have growth : rk (u (j+1)) - rk (u j) ≤ e (j+1)/4 + e j/4 := by
      let w i := R.sp (v false) (u i) 0 (d j)
      calc
        _ = (rk (w (j+1)) - rk (w j)) / d j := by
          rw [R.rk_sp, R.rk_sp, sub_zero, max_eq_left pos.le, ← mul_sub]
          field_simp
        _ ≤ dist (w (j+1)) (w j) / d j := by
          rw [dist_eq_rdist]; gcongr
          exact (le_abs_self _).trans (abs_rk_sub_le_rdist ..)
        _ ≤ _ := by
          refine (div_le_div_of_nonneg_right
            (dist_triangle _ (z false 0 (d j)) _) pos.le).trans ?_
          rw [add_div, dist_comm _ (w j)]
          exact add_le_add (herr _ _ _ pos le) (herr _ _ _ pos le_rfl)
    have small := hgap j
    rw [gap] at small
    rw [dist_eq_rdist, rdist, gap, gap, inf_comm (u (j+1)), mul_assoc, ← eq]
    linarith only [small, growth, he' j, he j]
  obtain ⟨U, hu'⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hr step)
  refine ⟨U, (dist_le_of_le_geometric_of_tendsto _ _ hr step hu' 0).trans_eq (by ring),
    fun i => ⟨(R.isClosed_approximable X).mem_of_tendsto hu' (Eventually.of_forall hu),
      Win.close_iff.mpr ?_⟩⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have bound := ((tendsto_const_nhds (x := U)).dist hu').add hl
  rw [dist_self, add_zero] at bound
  refine le_antisymm (by positivity) (ge_of_tendsto bound ?_)
  filter_upwards [hdlim.eventually (eventually_ge_atTop t)] with j hj
  exact (sp_triangle z U (u j) i ht).trans (add_le_add le_rfl (herr j i t ht hj))

end OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Pressure
