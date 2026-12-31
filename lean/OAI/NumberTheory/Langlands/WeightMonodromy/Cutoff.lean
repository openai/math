module
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! A smooth approximation to `1_{(-1,0]}` with controlled derivatives. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Cutoff

open Real Set Filter
open scoped ContDiff Topology

noncomputable section

def step (h x : ℝ) : ℝ := smoothTransition (-h⁻¹ * x)

lemma step_smooth (h : ℝ) : ContDiff ℝ ∞ (step h) :=
  smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)

lemma step_nonneg (h x : ℝ) : 0 ≤ step h x := smoothTransition.nonneg _
lemma step_le (h x : ℝ) : step h x ≤ 1 := smoothTransition.le_one _

lemma step_zero {h x : ℝ} (hh : 0 < h) (hx : 0 ≤ x) : step h x = 0 :=
  smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hx)

lemma step_one {h x : ℝ} (hh : 0 < h) (hx : x ≤ -h) : step h x = 1 := by
  apply smoothTransition.one_of_one_le
  rw [neg_mul, ← mul_neg, le_inv_mul_iff₀ hh, mul_one]
  linarith

def cutoff (h x : ℝ) : ℝ := step h x - step h (x + 1)

lemma cutoff_smooth (h : ℝ) : ContDiff ℝ ∞ (cutoff h) :=
  (step_smooth _).sub ((step_smooth _).comp (contDiff_id.add contDiff_const))

lemma cutoff_zero {h x : ℝ} (hh : h ∈ Ioc 0 1) (hx : x ∉ Icc (-2) 0) : cutoff h x = 0 := by
  obtain ⟨hh, h1⟩ := hh
  rw [mem_Icc, not_and_or] at hx
  rcases hx with hx | hx
  · rw [cutoff, step_one hh (by linarith), step_one hh (by linarith), sub_self]
  · rw [cutoff, step_zero hh (by linarith), step_zero hh (by linarith), sub_self]

private lemma transition_bound (n : ℕ) :
    ∃ C > 0, ∀ x, ‖iteratedDeriv n smoothTransition x‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((smoothTransition.contDiff (n := n)).continuous_iteratedDeriv (m := n) le_rfl).continuousOn
  refine ⟨max C 1, by positivity, fun x => ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (hC x hx).trans (le_max_left ..)
  refine le_trans ?_ (le_max_right ..)
  rw [mem_Icc, not_and_or] at hx
  rcases hx with hx|hx
  · have he : smoothTransition =ᶠ[𝓝 x] fun _ => 0 :=
      (eventually_lt_nhds (lt_of_not_ge hx)).mono fun _ ha => smoothTransition.zero_of_nonpos ha.le
    rw [he.iteratedDeriv_eq]
    simp
  · have he : smoothTransition =ᶠ[𝓝 x] fun _ => 1 :=
      (eventually_gt_nhds (lt_of_not_ge hx)).mono fun _ ha => smoothTransition.one_of_one_le ha.le
    rw [he.iteratedDeriv_eq]
    cases n <;> simp [iteratedDeriv_succ']

lemma step_bound (n : ℕ) : ∃ C > 0, ∀ h > 0, ∀ x,
    ‖iteratedDeriv n (step h) x‖ ≤ h⁻¹ ^ n * C := by
  obtain ⟨C,hC,h⟩ := transition_bound n
  refine ⟨C,hC,fun k hk x => ?_⟩
  unfold step
  rw [iteratedDeriv_comp_const_mul smoothTransition.contDiff]
  erw [norm_mul, norm_pow, norm_neg, norm_of_nonneg (inv_nonneg.mpr hk.le)]
  gcongr
  apply h

lemma cutoff_bound (n : ℕ) : ∃ C > 0, ∀ h > 0, ∀ x,
    ‖iteratedDeriv n (cutoff h) x‖ ≤ h⁻¹ ^ n * C := by
  obtain ⟨C,hC,b⟩ := step_bound n
  refine ⟨C+C, by positivity, fun h hh x => ?_⟩
  have hc := (step_smooth h).of_le (m := n) (WithTop.coe_le_coe.mpr le_top)
  change ‖iteratedDeriv n (step h - (fun y => step h (y + 1))) x‖ ≤ _
  rw [iteratedDeriv_sub hc.contDiffAt (by
    exact (hc.comp (contDiff_id.add contDiff_const)).contDiffAt), iteratedDeriv_comp_add_const,
    mul_add]
  exact (norm_sub_le ..).trans (add_le_add (b h hh _) (b h hh _))

/-- Allows the input weights to be tilted by an exponential (or any fixed factor). -/
lemma cutoff_mul_bound {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ∃ C > 0, ∀ h ∈ Ioc 0 1, ∀ x,
      ‖iteratedDeriv n (cutoff h * f) x‖ ≤ h⁻¹ ^ n * C := by
  choose C Cpos hc using cutoff_bound
  have hg (j : ℕ) : ∃ D > 0, ∀ x ∈ Icc (-2 : ℝ) 0, ‖iteratedDeriv j f x‖ ≤ D := by
    obtain ⟨D, hD⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 0)).exists_bound_of_continuousOn
      (hf.continuous_iteratedDeriv (m := j) (WithTop.coe_le_coe.mpr le_top)).continuousOn
    exact ⟨max D 1, by positivity, fun x hx => (hD x hx).trans (le_max_left ..)⟩
  choose D Dpos hd using hg
  let B := ∑ j ∈ Finset.range (n+1), n.choose j * C j * D (n-j)
  refine ⟨max B 1, by positivity, fun h hh x => ?_⟩
  have hp := hh.1
  by_cases hx : x ∈ Icc (-2 : ℝ) 0
  · rw [iteratedDeriv_mul (((cutoff_smooth h).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)
      (hf.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left B 1) (by positivity))
    unfold B
    rw [Finset.mul_sum]
    refine norm_sum_le_of_le _ fun j hj => ?_
    rw [norm_mul, norm_mul, Real.norm_natCast]
    have hC := Cpos j
    have h1 : h⁻¹ ^ j ≤ h⁻¹ ^ n :=
      pow_le_pow_right₀ ((one_le_inv₀ hp).mpr hh.2) (Finset.mem_range_succ_iff.mp hj)
    calc
      _ ≤ ↑(n.choose j) * (h⁻¹ ^ n * C j) * D (n - j) := by
        gcongr
        · exact (hc _ _ hp _).trans (mul_le_mul_of_nonneg_right h1 hC.le)
        · exact hd _ _ hx
      _ = _ := by ring
  · have he : cutoff h * f =ᶠ[𝓝 x] 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx]
      intro y hy
      simp [cutoff_zero hh hy]
    rw [he.iteratedDeriv_eq]
    exact le_trans (by simp : _ ≤ (0:ℝ)) (by positivity)

/-- Diagonal lemma upgrading varying `o(1)` exponent to some fixed exponent. -/
lemma uniformize {P : ℝ → ℝ → Prop}
    (H : ∀ a : ℝ → ℝ, (∀ T, 0 ≤ a T) → Tendsto a atTop (𝓝 0) →
      ∀ᶠ T in atTop, P T (a T)) {d : ℝ} (hd : 0 < d) :
    ∃ a ∈ Ioc 0 d, ∀ᶠ T in atTop, P T a := by
  classical
  by_contra! hb
  let f (n : ℕ) := d / (n + 1 : ℝ)
  have hf (n : ℕ) : f n ∈ Ioc 0 d := by
    unfold f
    exact ⟨by positivity, div_le_self hd.le (by simp)⟩
  have ht : Tendsto f atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop)
  have hg (n : ℕ) (t : ℝ) : ∃ T, t+1 ≤ T ∧ ¬ P T (f n) := by
    obtain ⟨T,hT,h⟩ := ((eventually_ge_atTop (t+1)).and_frequently (hb _ (hf n))).exists
    exact ⟨_,hT,h⟩
  choose Y hY bY using hg
  let T : ℕ → ℝ := Nat.rec (motive := fun _ => ℝ) (Y 0 0) (fun n t => Y (n+1) t)
  have b (n : ℕ) : ¬ P (T n) (f n) := by cases n <;> apply bY
  have mono : StrictMono T :=
    strictMono_nat_of_lt_succ fun n => (lt_add_one _).trans_le (hY _ _)
  have t : Tendsto T atTop atTop := by
    refine tendsto_atTop_mono ?_ tendsto_natCast_atTop_atTop
    intro n
    induction n with
    | zero => simpa [T] using ((by norm_num : (0:ℝ) ≤ 0+1).trans (hY 0 0))
    | succ n ih =>
      push_cast
      exact (add_le_add_left ih 1).trans (hY ..)
  let a (u : ℝ) := @dite ℝ (u ∈ range T) (Classical.propDecidable _) (fun h => f h.choose) (fun _ => 0)
  have ae (n : ℕ) : a (T n) = f n := by
    have h : T n ∈ range T := mem_range_self n
    unfold a
    rw [dite_eq_left h]
    congr 1
    apply mono.injective
    exact h.choose_spec
  have ta : Tendsto a atTop (𝓝 0) := by
    intro s hs
    obtain ⟨n, hn⟩ := mem_atTop_sets.mp (ht hs)
    change ∀ᶠ u in atTop, a u ∈ s
    filter_upwards [eventually_ge_atTop (T n)] with u hu
    rcases em (u ∈ range T) with h|h
    · obtain ⟨m,rfl⟩ := h
      rw [ae]
      exact hn m (mono.le_iff_le.mp hu)
    · simpa [a,h] using mem_of_mem_nhds hs
  have ap (u : ℝ) : 0 ≤ a u := by
    unfold a
    split
    · exact (hf _).1.le
    · exact le_rfl
  obtain ⟨n,h⟩ := (t.eventually (H a ap ta)).exists
  rw [ae] at h
  exact b n h

def width (a T : ℝ) := Real.exp (-(a * max T 0))

lemma width_mem {a : ℝ} (ha : 0 ≤ a) (T : ℝ) : width a T ∈ Ioc 0 1 := by
  refine ⟨exp_pos _, exp_le_one_iff.mpr (neg_nonpos.mpr ?_)⟩
  positivity

structure Test (φ : ℝ → ℝ → ℝ) : Prop where
  smooth (T : ℝ) : ContDiff ℝ ∞ (φ T)
  supp (T : ℝ) : Function.support (φ T) ⊆ Icc (-2) 0
  bound (n : ℕ) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ T in atTop, ∀ x, ‖iteratedDeriv n (φ T) x‖ ≤ exp (ε*T)

lemma cutoff_test {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (a : ℝ → ℝ) (ha : ∀ T, 0 ≤ a T) (hta : Tendsto a atTop (𝓝 0)) :
    Test (fun T => cutoff (width (a T) T) * f) := by
  refine ⟨fun T => (cutoff_smooth _).mul hf, ?_, ?_⟩
  · intro T x h
    contrapose! h
    exact Function.notMem_support.mpr (by simp [cutoff_zero (width_mem (ha T) T) h])
  · intro n ε hε
    obtain ⟨C,hC,b⟩ := cutoff_mul_bound hf n
    have h₁ : Tendsto (fun T => n * a T) atTop (𝓝 0) := by
      simpa using hta.const_mul (n : ℝ)
    have h₂ : Tendsto (fun T => exp (ε/2 * T)) atTop atTop :=
      tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by positivity))
    filter_upwards [h₁.eventually_le_const (half_pos hε),
      h₂.eventually (eventually_ge_atTop C), eventually_ge_atTop 0] with T h₁ h₂ ht x
    refine (b _ (width_mem (ha T) T) x).trans ?_
    refine (mul_le_mul_of_nonneg_left h₂ ?_).trans ?_
    · have := (width_mem (ha T) T).1
      positivity
    rw [width, max_eq_left ht, exp_neg, inv_inv, ← exp_nat_mul, ← exp_add, exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_right h₁ ht]

end

end OAI.NumberTheory.Langlands.WeightMonodromy.Cutoff
