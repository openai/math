module

public import OAI.NumberTheory.Langlands.PNT.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Window estimates for the joint Sato–Tate consequence. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Blocks

open Filter Topology

open Real PNT
open scoped Classical

/-- A testing interval (a, b]. -/
structure Window where
  a : ℝ
  b : ℝ
  one_le : 1 ≤ a
  lt : a < b

namespace Window

def len (w : Window) := w.b - w.a

lemma len_pos (w : Window) : 0 < w.len := sub_pos.mpr w.lt

lemma one_lt (w : Window) : 1 < w.b := w.one_le.trans_lt w.lt

def err (x : ℝ) := √x * (1 + log x)^2

lemma mono_err {x y : ℝ} (hx : 1 ≤ x) (hy : x ≤ y) : err x ≤ err y := by
  have := log_nonneg hx
  unfold err
  gcongr

/-- Windows going to infinity with width asymptotically larger than
`√b * (1 + log b)^2`. -/
structure Broad (l : Filter Window) : Prop where
  top : Tendsto b l atTop
  width : Tendsto (fun w => err w.b / w.len) l (𝓝 0)

variable {ι : Type} (S : Size ι) (s : Set ι)

def band (w : Window) : Finset ι :=
  ((S.through w.b) \ S.through w.a).filter (· ∈ s)

@[simp]
lemma mem_band (w : Window) {i : ι} : i ∈ w.band S s ↔ w.a < S.q i ∧ S.q i ≤ w.b ∧ i ∈ s := by
  simp [band]
  tauto

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Sharp (f : ι → E) (d : E) : Prop :=
  ∃ C > 0, ∀ X : ℝ, 1 ≤ X →
    ‖S.theta (s.indicator f) X - (X-1) • d‖ ≤ C * err X

variable {S s} {f : ι → E} {d : E}

lemma Sharp.band_bound (h : Sharp S s f d) :
    ∃ C > 0, ∀ w : Window,
      ‖(∑ i ∈ w.band S s, S.L i • f i) - w.len • d‖ ≤ C * err w.b := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨2*C, by positivity, fun w => ?_⟩
  have e :
      (∑ i ∈ w.band S s, S.L i • f i) =
        S.theta (s.indicator f) w.b - S.theta (s.indicator f) w.a := by
    rw [band, Size.theta, Size.theta, ← Finset.sum_sdiff_eq_sub (S.through_mono w.lt.le),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ s <;> simp [hi]
  rw [e, show w.len = (w.b-1)-(w.a-1) by unfold len; ring, sub_smul,
    sub_sub_sub_comm]
  refine (norm_sub_le ..).trans ((add_le_add (h _ w.one_lt.le) (h _ w.one_le)).trans ?_)
  nlinarith [mono_err w.one_le w.lt.le]

variable (S s)

inductive Kind
| logs
| count

def rate (m : Kind) (w : Window) (i : ι) : ℝ :=
  match m with
  | .logs => S.L i / w.len
  | .count => log w.b / w.len

lemma rate_pos (m : Kind) (w : Window) (i : ι) : 0 < w.rate S m i := by
  cases m
  · exact div_pos (S.L_pos i) w.len_pos
  · exact div_pos (log_pos w.one_lt) w.len_pos

def test (m : Kind) (f : ι → E) (w : Window) :=
  ∑ i ∈ w.band S s, w.rate S m i • f i

variable {S s} {l : Filter Window}

lemma Sharp.test_logs (h : Sharp S s f d) (hl : Broad l) :
    Tendsto (test S s .logs f) l (𝓝 d) := by
  obtain ⟨C, -, h⟩ := h.band_bound
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) ?_
    (show Tendsto (fun w => C * (err w.b / w.len)) l _ by simpa using hl.width.const_mul C))
  intro w
  rw [dist_eq_norm, ← mul_div_assoc, le_div_iff₀ w.len_pos, mul_comm]
  rw [← Real.norm_of_nonneg w.len_pos.le, ← norm_smul, smul_sub, test, Finset.smul_sum]
  simpa [rate, smul_smul, mul_div_cancel₀ _ w.len_pos.ne'] using h w

lemma err_small {r : ℝ} (hr : 1/2 < r) :
    Tendsto (fun x : ℝ => err x / x^r) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => 4 * (log x ^ 2 / x ^ (r-1/2))) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_rpow_atTop 2 (sub_pos.mpr hr)).tendsto_div_nhds_zero.const_mul 4
  apply squeeze_zero' _ _ h
  · filter_upwards [eventually_gt_atTop 0] with x hx
    unfold err
    positivity
  · filter_upwards [eventually_gt_atTop 0, tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
      with x hx hlog
    rw [err, rpow_sub hx, ← sqrt_eq_rpow, div_div_eq_mul_div, ← mul_div_assoc, ← mul_assoc,
      mul_comm _ (√x)]
    have : (1 + log x)^2 ≤ 4 * log x ^ 2 := by nlinarith
    gcongr

lemma broad_of_pow {r : ℝ} (hr : 1/2 < r) (hl : Tendsto b l atTop)
    (hw : ∀ᶠ w in l, w.b^r ≤ w.len) : Broad l := by
  refine ⟨hl, squeeze_zero' ?_ ?_ ((err_small hr).comp hl)⟩
  · exact Eventually.of_forall fun w => div_nonneg (by unfold err; positivity) w.len_pos.le
  · filter_upwards [hw] with w h
    simp only [Function.comp_apply]
    exact div_le_div_of_nonneg_left (by unfold err; positivity)
      (rpow_pos_of_pos (by linarith [w.one_lt]) _) h

open scoped Finset

private lemma few (h : Sharp S s (fun _ => (1 : ℝ)) 1) :
    ∀ᶠ x in atTop, (#((S.through x).filter (· ∈ s)) : ℝ) ≤ (2 / log 2)*x := by
  obtain ⟨C, -, h⟩ := h
  have t : Tendsto (fun x => C * err x / x) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using (err_small (r := 1) (by norm_num)).const_mul C
  filter_upwards [eventually_ge_atTop 1, t.eventually_lt_const zero_lt_one] with x hx hx'
  rw [div_mul_eq_mul_div, le_div_iff₀ (log_pos (by norm_num))]
  calc
    _ = ∑ _ ∈ (S.through x).filter (· ∈ s), log 2 := by simp
    _ ≤ S.theta (s.indicator (fun _ => (1 : ℝ))) x := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : i ∈ s
      · simpa [hi, Size.L] using log_le_log (by norm_num : (0 : ℝ)<2)
          (by exact_mod_cast S.two_le i : (2 : ℝ) ≤ S.q i)
      · simp [hi]
    _ ≤ _ := by
      rw [div_lt_iff₀ (by linarith)] at hx'
      specialize h x hx
      rw [smul_eq_mul, Real.norm_eq_abs, abs_le] at h
      linarith

private def lost (S : Size ι) (s : Set ι) (w : Window) :=
  ∑ i ∈ w.band S s, |w.rate S .count i - w.rate S .logs i|

private lemma lost_bound (w : Window) {e : ℝ} (he : 0 < e) {r : ℝ} (hr : r = 1/(1+e))
    (hw : w.b^r ≤ w.b/2) :
    lost S s w ≤
      e * w.test S s .logs (fun _ => (1 : ℝ)) +
      (#((S.through (w.b^r)).filter (· ∈ s)) : ℝ) * (log w.b / (w.b/2)) := by
  have hb : 0 < w.b := zero_lt_one.trans w.one_lt
  have hlog := log_pos w.one_lt
  let q := (S.through (w.b^r)).filter (· ∈ s)
  let c := log w.b / (w.b/2)
  have hq : (∑ i ∈ w.band S s, if i ∈ q then c else 0) ≤ q.card * c := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc : 0 ≤ c := by unfold c; positivity
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card (by intro i hi; exact (Finset.mem_filter.mp hi).2))) hc
  refine le_trans ?_ (add_le_add le_rfl hq)
  rw [test, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨ha, hi, hs⟩ := (mem_band ..).mp hi
  simp only [rate, smul_eq_mul, mul_one, ← sub_div]
  have hlo : S.L i ≤ log w.b := log_le_log (S.pos i) hi
  rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hlo) w.len_pos.le)]
  simp only [q, Finset.mem_filter, S.mem_through, hs, and_true]
  have hl := S.L_pos i
  split_ifs with h
  · apply le_add_of_nonneg_of_le
    · exact mul_nonneg he.le (div_nonneg hl.le w.len_pos.le)
    · unfold c
      have hw' : w.b/2 ≤ w.len := by unfold len; linarith
      gcongr
      linarith
  · rw [add_zero, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ w.len_pos.le
    have h' : log (w.b^r) ≤ S.L i :=
      log_le_log (rpow_pos_of_pos hb _) (le_of_not_ge h)
    rw [log_rpow hb, hr, one_div, inv_mul_le_iff₀ (by positivity)] at h'
    linarith

private lemma lost_small (h : Sharp S s (fun _ => (1 : ℝ)) 1) (hl : Broad l) :
    Tendsto (lost S s) l (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ hn => Eventually.of_forall fun w =>
    hn.trans_le (Finset.sum_nonneg fun _ _ => abs_nonneg _), ?_⟩
  intro ε hε
  let r := 1/(1 + ε/2)
  have hr0 : 0 < r := by unfold r; positivity
  have hr : 0 < 1-r := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  let c := 2 / log 2
  have t := ((h.test_logs hl).const_mul (ε/2)).add
    (((isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero.comp hl.top).const_mul (2*c))
  filter_upwards [t.eventually_lt_const (show _ < ε by linarith),
    ((tendsto_rpow_atTop hr).comp hl.top).eventually (eventually_ge_atTop 2),
    ((tendsto_rpow_atTop hr0).comp hl.top).eventually (few h)] with w ht hw hc
  have hb := zero_lt_one.trans w.one_lt
  change 2 ≤ w.b^(1-r) at hw
  rw [rpow_sub hb, rpow_one, le_div_iff₀ (by positivity)] at hw
  refine (lost_bound w (half_pos hε) (show r = _ from rfl) (by linarith)).trans_lt ?_
  refine lt_of_le_of_lt (add_le_add le_rfl ?_) ht
  have := log_pos w.one_lt
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
  change c * w.b^r * _ ≤ 2*c * (log w.b / w.b^(1-r))
  rw [rpow_sub hb, rpow_one, div_div_eq_mul_div, div_div_eq_mul_div]
  apply le_of_eq
  ring

lemma Sharp.test_all (h : Sharp S s f d) (h₁ : Sharp S s (fun _ => (1 : ℝ)) 1)
    {M : ℝ} (hf : ∀ i, ‖f i‖ ≤ M) (hl : Broad l) (m : Kind) :
    Tendsto (test S s m f) l (𝓝 d) := by
  cases m
  · exact h.test_logs hl
  refine (h.test_logs hl).congr_dist (squeeze_zero (fun _ => dist_nonneg) ?_
    (by simpa using (lost_small h₁ hl).mul_const M :
      Tendsto (fun w => lost S s w * M) l (𝓝 0)))
  intro w
  rw [dist_comm, dist_eq_norm, test, test, ← Finset.sum_sub_distrib, lost, Finset.sum_mul]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← sub_smul, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hf _) (abs_nonneg _)

end Window
