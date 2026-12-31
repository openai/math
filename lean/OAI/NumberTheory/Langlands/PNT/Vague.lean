module

public import OAI.NumberTheory.Langlands.PNT.HasPrimeLaw.Windows
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
Vague convergence in log-time, via subdivision into short intervals. Tests are real; weights
may be complex (or normed-vector-valued) when majorized by weights satisfying a prime law.
-/

namespace OAI.NumberTheory.Langlands.PNT
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b : ℝ} {f : ℝ → ℝ}

namespace Size
variable (S : Size ι) (w : ι → E)

/-- Weighted test sum in translated log window `(t+a,t+b]`. -/
@[expose] public def test (f : ℝ → ℝ) (t a b : ℝ) : E :=
  ∑ i ∈ S.window (Ioc (t+a) (t+b)), (S.L i / S.q i * f (S.L i - t)) • w i

private lemma test_osc (t : ℝ) {v : ι → ℝ} (hv : ∀ i, ‖w i‖ ≤ v i)
    {x ε : ℝ} (h : ∀ u ∈ Ioc a b, |f u - x| ≤ ε) :
    ‖S.test w f t a b - x • S.mass w (Ioc (t+a) (t+b))‖ ≤
      ε * S.mass v (Ioc (t+a) (t+b)) := by
  rw [test, mass, Finset.smul_sum, ← Finset.sum_sub_distrib, mass, Finset.mul_sum]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum ?_)
  intro i hi
  obtain ⟨hl, hr⟩ := (S.mem_window bddAbove_Ioc).mp hi
  have hi' := h (S.L i - t) ⟨by linarith, by linarith⟩
  have hp := div_nonneg (S.L_pos i).le (S.pos i).le
  rw [smul_smul, mul_comm x, ← sub_smul, ← mul_sub, norm_smul, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg hp, smul_eq_mul, ← mul_assoc ε, mul_comm ε]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hi' hp) (hv i) (norm_nonneg _)
    (mul_nonneg hp ((abs_nonneg _).trans hi'))

private lemma test_add (t : ℝ) {c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    S.test w f t a b + S.test w f t b c = S.test w f t a c := by
  have he : Ioc (t+b) (t+c) = Ioc (t+a) (t+c) \ Ioc (t+a) (t+b) := by
    ext x
    simp only [mem_Ioc, Set.mem_sdiff]
    constructor
    · rintro ⟨hl, hr⟩
      exact ⟨⟨by linarith, hr⟩, fun hm => hl.not_ge hm.2⟩
    · rintro ⟨⟨hl,hr⟩,hn⟩
      exact ⟨lt_of_not_ge fun hh => hn ⟨hl, hh⟩, hr⟩
  rw [test, test, test, he, S.sum_window_sdiff _ bddAbove_Ioc]
  · abel
  · exact Ioc_subset_Ioc le_rfl (by gcongr)

end Size

namespace HasPrimeLaw
variable [CompleteSpace E]
  {S : Size ι} {w : ι → E} {v : ι → ℝ} {d : E} {e : ℝ} {r r' : Rate}

private lemma test_local (h : HasPrimeLaw r S w d) (hv : HasPrimeLaw r' S v e)
    (hd : ∀ i, ‖w i‖ ≤ v i) (hab : a < b) (hf : ContinuousOn f (Icc a b))
    {ε : ℝ} (hε : 0 < ε) (hosc : ∀ u ∈ Ioc a b, |f u - f a| ≤ ε) :
    ∀ᶠ t in atTop, ‖S.test w f t a b - (∫ x in a..b, f x) • d‖ <
      ε * (b-a) * (|e| + ‖d‖ + 1) := by
  let I := ∫ x in a..b, f x
  have hI : ‖f a • (b-a) • d - I • d‖ ≤ ε * (b-a) * ‖d‖ := by
    rw [smul_smul, ← sub_smul, norm_smul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hc := hf.intervalIntegrable_of_Icc (μ := volume) hab.le
    have he : I - f a * (b-a) = ∫ x in a..b, f x - f a := by
      rw [intervalIntegral.integral_sub hc intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, mul_comm (b-a)]
    rw [norm_sub_rev, he]
    have ho : ∀ x ∈ uIoc a b, ‖f x - f a‖ ≤ ε := by
      rw [uIoc_of_le hab.le]
      simpa using hosc
    simpa only [abs_of_pos (sub_pos.mpr hab)] using
      intervalIntegral.norm_integral_le_of_norm_le_const ho
  let win (t : ℝ) := Ioc (t+a) (t+b)
  have hw : ∀ t, Window (t+a) (t+b) (win t) := fun t => .Ioc (by gcongr)
  have hlim : Tendsto (fun t =>
      ε * S.mass v (win t) + ‖f a • S.mass w (win t) - I • d‖) atTop
      (𝓝 (ε * ((b-a) * e) + ‖f a • (b-a) • d - I • d‖)) :=
    ((hv.mass_window _ _ _ hw).const_mul ε).add
      ((tendsto_const_nhds.smul (h.mass_window _ _ _ hw)).sub tendsto_const_nhds).norm
  have hl : ε * ((b-a) * e) + ‖f a • (b-a) • d - I • d‖ <
      ε * (b-a) * (|e| + ‖d‖ + 1) := by
    have hp := mul_pos hε (sub_pos.mpr hab)
    linarith only [mul_le_mul_of_nonneg_left (le_abs_self e) hp.le, hI, hp]
  filter_upwards [hlim.eventually (eventually_lt_nhds hl)] with t ht
  exact (norm_sub_le_norm_sub_add_norm_sub _ (f a • S.mass w (win t)) _).trans_lt
    ((add_le_add_left (S.test_osc w t hd hosc) _).trans_lt ht)

private lemma interval_induction (P : ℝ → ℝ → Prop) (hab : a < b) {δ : ℝ} (hδ : 0 < δ)
    (hsmall : ∀ x y, a ≤ x → x < y → y ≤ b → y-x < δ → P x y)
    (hadd : ∀ x y z, a ≤ x → x < y → y < z → z ≤ b → P x y → P y z → P x z) : P a b := by
  have hi (n : ℕ) : ∀ x y, a ≤ x → x < y → y ≤ b → y-x < 2^n * δ → P x y := by
    induction n with
    | zero => simpa using hsmall
    | succ n ih =>
      intro x y hx hxy hy h
      rw [pow_succ] at h
      have hx' : x < (x+y)/2 := by linarith
      have hy' : (x+y)/2 < y := by linarith
      exact hadd x _ y hx hx' hy' hy
        (ih x _ hx hx' (hy'.le.trans hy) (by linarith))
        (ih _ y (hx.trans hx'.le) hy' hy (by linarith))
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((b-a)/δ) (by norm_num : (1:ℝ) < 2)
  exact hi n a b le_rfl hab le_rfl ((div_lt_iff₀ hδ).mp hn)

private lemma test_eventually (h : HasPrimeLaw r S w d) (hv : HasPrimeLaw r' S v e)
    (hd : ∀ i, ‖w i‖ ≤ v i) (hab : a < b) (hf : ContinuousOn f (Icc a b))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ‖S.test w f t a b - (∫ x in a..b, f x) • d‖ <
      ε * (b-a) * (|e| + ‖d‖ + 1) := by
  obtain ⟨δ,hδ,ho⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) ε hε
  refine interval_induction (fun x y => ∀ᶠ t in atTop,
    ‖S.test w f t x y - (∫ z in x..y, f z) • d‖ <
      ε * (y-x) * (|e| + ‖d‖ + 1)) hab hδ ?_ ?_
  · intro x y hx hxy hy hs
    refine h.test_local hv hd hxy (hf.mono (Icc_subset_Icc hx hy)) hε ?_
    rintro u ⟨hu,hu'⟩
    rw [← Real.dist_eq]
    refine (ho u ⟨hx.trans hu.le, hu'.trans hy⟩ x ⟨hx, hxy.le.trans hy⟩ ?_).le
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu)]
    linarith
  · intro x y z hx hxy hyz hz hi hj
    have hl := (hf.mono (Icc_subset_Icc hx (hyz.le.trans hz))).intervalIntegrable_of_Icc
      (μ := volume) hxy.le
    have hr := (hf.mono (Icc_subset_Icc (hx.trans hxy.le) hz)).intervalIntegrable_of_Icc
      (μ := volume) hyz.le
    filter_upwards [hi, hj] with t ht ht'
    rw [← S.test_add w t hxy.le hyz.le,
      ← intervalIntegral.integral_add_adjacent_intervals hl hr, add_smul, add_sub_add_comm]
    refine (norm_add_le ..).trans_lt ((add_lt_add ht ht').trans_le (le_of_eq ?_))
    ring

/-- Vague convergence for interval tests. -/
public lemma test_limit (h : HasPrimeLaw r S w d) (hv : HasPrimeLaw r' S v e)
    (hd : ∀ i, ‖w i‖ ≤ v i) (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    Tendsto (fun t => S.test w f t a b) atTop (𝓝 ((∫ x in a..b, f x) • d)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp := sub_pos.mpr hab
  have hc : 0 < (b-a) * (|e| + ‖d‖ + 1) := by positivity
  filter_upwards [h.test_eventually hv hd hab hf (div_pos hε hc)] with t ht
  rw [mul_assoc, div_mul_cancel₀ _ hc.ne'] at ht
  exact (dist_eq_norm ..).trans_lt ht

/-- Vague convergence in log-time. -/
public lemma vague (h : HasPrimeLaw r S w d) (hv : HasPrimeLaw r' S v e)
    (hd : ∀ i, ‖w i‖ ≤ v i) (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun t => ∑' i, (S.L i / S.q i * f (S.L i - t)) • w i)
      atTop (𝓝 ((∫ x, f x) • d)) := by
  obtain ⟨a,ha⟩ := hc.bddBelow
  obtain ⟨b,hb⟩ := hc.bddAbove
  have hlo : a-1 < max a b := (sub_lt_self _ one_pos).trans_le (le_max_left _ _)
  have hzero : ∀ x ∉ Ioc (a-1) (max a b), f x = 0 := by
    intro x hx
    by_contra hne
    have hm : x ∈ tsupport f := subset_closure hne
    exact hx ⟨(sub_lt_self _ one_pos).trans_le (ha hm), (hb hm).trans (le_max_right ..)⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    ← intervalIntegral.integral_of_le hlo.le]
  refine (h.test_limit hv hd hlo hf.continuousOn).congr ?_
  intro t
  refine (tsum_eq_sum (s := S.window (Ioc (t+(a-1)) (t+max a b))) ?_).symm
  intro i hi
  rw [hzero _ _, mul_zero, zero_smul]
  rintro ⟨hl,hr⟩
  exact hi ((S.mem_window bddAbove_Ioc).mpr ⟨by linarith, by linarith⟩)

public lemma vague_nonneg {w : ι → ℝ} {d : ℝ}
    (h : HasPrimeLaw r S w d) (hw : ∀ i, 0 ≤ w i)
    (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun t => ∑' i, S.L i / S.q i * f (S.L i - t) * w i)
      atTop (𝓝 ((∫ x, f x) * d)) :=
  h.vague h (fun i => by rw [Real.norm_eq_abs, abs_of_nonneg (hw i)]) hf hc

end HasPrimeLaw
end
end OAI.NumberTheory.Langlands.PNT
