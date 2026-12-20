module

public import OAI.NumberTheory.RankCircuits.LT.Arch.Shell
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Arcosh

/-!
# Making knobs of various kinds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

namespace Profile

def half (x : ℝ) : ℝ := Real.sqrt (Real.smoothTransition x * x + 2)

private lemma half_aux (x : ℝ) : 0 < Real.smoothTransition x * x + 2 := by
  rcases le_total x 0 with h | h
  · rw [Real.smoothTransition.zero_of_nonpos h]
    simp
  · have := Real.smoothTransition.nonneg x
    positivity

lemma half_pos (x : ℝ) : 0 < half x := Real.sqrt_pos.2 (half_aux x)

lemma half_smooth : ContDiff ℝ ∞ half :=
  ((Real.smoothTransition.contDiff.mul contDiff_id).add contDiff_const).sqrt
    (fun x ↦ (half_aux x).ne')

lemma half_top : Tendsto half atTop atTop := by
  have h : Tendsto (fun x : ℝ ↦ x+2) atTop atTop :=
    tendsto_atTop_mono (fun x ↦ by dsimp; linarith) tendsto_id
  apply (Real.tendsto_sqrt_atTop.comp h).congr'
  filter_upwards [eventually_ge_atTop 1] with x hx
  simp [half, Real.smoothTransition.one_of_one_le hx]

lemma double_cosh (t : ℝ) : (2 * Real.cosh (t/2))^2 - 2 = 2 * Real.cosh t := by
  have := Real.cosh_two_mul (t/2)
  rw [show 2*(t/2)=t by ring] at this
  linarith [Real.cosh_sq (t/2)]

lemma half_cosh (t : ℝ) : half (2 * Real.cosh t) = 2 * Real.cosh (t/2) := by
  rw [half, Real.smoothTransition.one_of_one_le (by linarith [Real.one_le_cosh t]),
    one_mul, ← double_cosh, sub_add_cancel, Real.sqrt_sq (by positivity)]

variable (p : Profile)

def wave (t : ℝ) : ℝ := p (2 * Real.cosh t)

lemma wave_smooth : ContDiff ℝ ∞ p.wave :=
  p.smooth.comp (contDiff_const.mul Real.contDiff_cosh)

lemma wave_compact : HasCompactSupport p.wave := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 p.tail
  refine .of_support_subset_isCompact (isCompact_Icc (a := -a) (b := a)) ?_
  intro t ht
  have : 2 * Real.cosh t < a := lt_of_not_ge fun h ↦ ht (ha _ h)
  rw [Real.cosh_eq] at this
  constructor <;> linarith [Real.exp_pos t, Real.exp_pos (-t),
    Real.add_one_le_exp t, Real.add_one_le_exp (-t)]

lemma wave_integral_pos (hp : 0 ≤ p.wave) (ht : 0 < p.wave 0) :
    0 < ∫ t, p.wave t :=
  integral_pos_of_integrable_nonneg_nonzero p.wave_smooth.continuous
    (p.wave_smooth.continuous.integrable_of_hasCompactSupport p.wave_compact)
    hp ht.ne'

def RealizesOdd (r : Profile) : Prop :=
  ∀ t, 2 * Real.cosh (t / 2) * shell ℝ r (2 * Real.cosh t) = p.wave t

def RealizesComplex (c : Profile) : Prop :=
  ∀ t, shell ℂ c (2 * Real.cosh (t / 2)) = p.wave t

lemma exists_odd : ∃ r, p.RealizesOdd r := by
  obtain ⟨r,h⟩ :=
    (p.times _ (half_smooth.inv (fun x ↦ (half_pos x).ne'))).exists_shell_real
  refine ⟨r, fun t ↦ ?_⟩
  rw [h]
  simp only [times, Pi.inv_apply, wave, half_cosh]
  field_simp

lemma exists_complex : ∃ c, p.RealizesComplex c := by
  have h2 : Tendsto (fun x : ℝ ↦ x^2 - 2) atTop atTop := by
    apply tendsto_atTop_mono' _ _ tendsto_id
    filter_upwards [eventually_ge_atTop 2] with x hx
    dsimp; nlinarith
  obtain ⟨c,h⟩ := (p.comp _ (by fun_prop) h2).exists_shell_complex
  refine ⟨c, fun t ↦ ?_⟩
  rw [h]
  simp [comp, wave, double_cosh]

lemma exists_knob_scaled {r c : Profile} {a : ℝ}
    (hr : p.RealizesOdd r) (hc : p.RealizesComplex c)
    (hp : 0 ≤ p.wave) (ha : 0 ≤ a) (hn : a * (∫ t, p.wave t) = 1) :
    ∃ h : Knob, (∀ t, h.curve t = a * p.wave t) ∧
      h.realOdd = r.scale a ∧ h.complexEven = c.scale a := by
  obtain ⟨s,hs⟩ := p.exists_shell_real
  refine ⟨{
    curve t := a * p.wave t
    curve_smooth := contDiff_const.mul p.wave_smooth
    curve_compact := p.wave_compact.mul_left
    curve_even := fun t ↦ by simp [wave]
    curve_nonneg := fun t ↦ mul_nonneg ha (hp t)
    curve_one := by rw [integral_const_mul]; exact hn
    realEven := s.scale a
    realOdd := r.scale a
    complexEven := c.scale a
    abel_realEven := fun t ↦ by rw [shell_scale, hs]; rfl
    abel_realOdd := fun t ↦ by rw [shell_scale, ← hr]; ring
    abel_complexEven := fun t ↦ by rw [shell_scale, hc]
  }, fun _ ↦ rfl, rfl, rfl⟩

lemma exists_knob (hp : 0 ≤ p.wave) (hn : (∫ t, p.wave t) = 1) :
    ∃ h : Knob, h.curve = p.wave := by
  obtain ⟨r,hr⟩ := p.exists_odd
  obtain ⟨c,hc⟩ := p.exists_complex
  obtain ⟨h,hw,-⟩ := p.exists_knob_scaled hr hc hp zero_le_one (by rw [one_mul, hn])
  exact ⟨h, funext fun t ↦ by rw [hw, one_mul]⟩

lemma exists_knob_pos {r c : Profile} (hr : p.RealizesOdd r) (hc : p.RealizesComplex c)
    (hp : 0 ≤ p.wave) (h0 : 0 < p.wave 0) :
    ∃ (h : Knob) (a : ℝ), 0 < h.curve 0 ∧ 0 < a ∧
      h.realOdd = r.scale a ∧ h.complexEven = c.scale a := by
  have hi := p.wave_integral_pos hp h0
  have ha := inv_pos.2 hi
  obtain ⟨h, hw, hr', hc'⟩ :=
    p.exists_knob_scaled hr hc hp ha.le (inv_mul_cancel₀ hi.ne')
  exact ⟨h, _, by rw [hw]; exact mul_pos ha h0, ha, hr', hc'⟩

lemma exists_odd_knob (hp : 0 ≤ p.val) (y : ℝ) (hy : 2 ≤ y) (hpy : 0 < p y) :
    ∃ (h : Knob) (a : ℝ), 0 < h.curve 0 ∧ 0 < a ∧ h.realOdd = p.scale a := by
  let q := (p.wrap ℝ).times _ half_smooth
  have hr : q.RealizesOdd p := fun t ↦ by simp [wave, q, times, wrap_apply, half_cosh, mul_comm]
  obtain ⟨c,hc⟩ := q.exists_complex
  have hq : 0 ≤ q.wave := by
    intro t
    rw [← hr]
    exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ show (0:ℝ) ≤ _ from hp _)
  have h0 : 0 < q.wave 0 := by
    rw [← hr, Real.cosh_zero, mul_one]
    exact mul_pos (by positivity) (p.shell_pos _ hp _ y hy hpy)
  obtain ⟨k,a,hk,ha,hr',-⟩ := q.exists_knob_pos hr hc hq h0
  exact ⟨k,a,hk,ha,hr'⟩

lemma exists_complex_knob (hp : 0 ≤ p.val) (y : ℝ) (hy : 2 ≤ y) (hpy : 0 < p y) :
    ∃ (h : Knob) (a : ℝ), 0 < h.curve 0 ∧ 0 < a ∧ h.complexEven = p.scale a := by
  let q := (p.wrap ℂ).comp _ half_smooth half_top
  have hc : q.RealizesComplex p := fun t ↦ by simp [wave, q, comp, wrap_apply, half_cosh]
  obtain ⟨r,hr⟩ := q.exists_odd
  have hq : 0 ≤ q.wave := by
    intro t
    rw [← hc]
    exact integral_nonneg fun _ ↦ hp _
  have h0 : 0 < q.wave 0 := by
    rw [← hc, zero_div, Real.cosh_zero, mul_one]
    exact p.shell_pos _ hp _ y hy hpy
  obtain ⟨k,a,hk,ha,-,hc'⟩ := q.exists_knob_pos hr hc hq h0
  exact ⟨k,a,hk,ha,hc'⟩

lemma exists_wave {f : ℝ → ℝ}
    (hs : ContDiff ℝ ∞ f) (he : f.Even)
    (hz : ∀ t : ℝ, |t| ≤ 1 → f t = 0) (hf : ∀ᶠ t in atTop, f t = 0) :
    ∃ q : Profile, q.wave = f := by
  let u := fun x ↦ Real.arcosh (max (x/2) 1)
  have hu : ContDiff ℝ ∞ (f ∘ u) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : 2 < x
    · refine ((hs.contDiffAt.comp _ ((Real.contDiffAt_arcosh
          (x := x/2) (by rw [mem_Ioi]; linarith)).comp (f := fun x : ℝ ↦ x / 2)
          x (by fun_prop)))).congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds hx] with y hy
      simp [u, max_eq_left (show 1 ≤ y/2 by linarith)]
    · have h1 : 1 < Real.cosh 1 := by
        apply (Real.arcosh_lt_arcosh zero_lt_one (Real.cosh_pos _)).mp
        rw [Real.arcosh_zero, Real.arcosh_cosh zero_le_one]; norm_num
      refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [eventually_lt_nhds (show x < 2 * Real.cosh 1 by linarith)] with y hy
      apply hz
      dsimp [u]
      rw [abs_of_nonneg (Real.arcosh_nonneg (le_max_right _ _))]
      calc
        _ ≤ Real.arcosh (Real.cosh 1) :=
          (Real.arcosh_le_arcosh (by positivity) (Real.cosh_pos _)).2
            (max_le (by linarith) h1.le)
        _ = _ := Real.arcosh_cosh zero_le_one
  have ht : Tendsto u atTop atTop := by
    rw [tendsto_atTop]
    intro y
    filter_upwards [eventually_ge_atTop (2 * Real.cosh |y|)] with x hx
    calc
      y ≤ |y| := le_abs_self _
      _ = Real.arcosh (Real.cosh |y|) := (Real.arcosh_cosh (abs_nonneg _)).symm
      _ ≤ u x :=
        (Real.arcosh_le_arcosh (Real.cosh_pos _) (by positivity)).2
          ((show Real.cosh |y| ≤ x/2 by linarith).trans (le_max_left _ _))
  refine ⟨⟨_, hu, ht.eventually hf⟩, funext fun x ↦ ?_⟩
  change f (u _) = _
  dsimp [u]
  rw [mul_div_cancel_left₀ _ (by norm_num), max_eq_left (Real.one_le_cosh x)]
  rcases le_total 0 x with hx | hx
  · rw [Real.arcosh_cosh hx]
  · rw [← Real.cosh_neg x, Real.arcosh_cosh (neg_nonneg.mpr hx), he]

lemma exists_profile_nhds (y : ℝ) {s : Set ℝ} (hs : s ∈ 𝓝 y) :
    ∃ p : Profile, 0 ≤ p.val ∧ 0 < p y ∧ ∀ x, p x ≠ 0 → x ∈ s := by
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp hs
  let f := fun x ↦ Real.smoothTransition (r^2 - (x-y)^2)
  have ht : ∀ᶠ x in atTop, f x = 0 := by
    filter_upwards [eventually_ge_atTop (y+r)] with x hx
    exact Real.smoothTransition.zero_of_nonpos (by nlinarith)
  refine ⟨⟨f, Real.smoothTransition.contDiff.comp (by fun_prop), ht⟩,
    fun x ↦ Real.smoothTransition.nonneg _,
    Real.smoothTransition.pos_of_pos (by nlinarith), fun x hx ↦ hrs ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  have : 0 < r^2 - (x-y)^2 :=
    lt_of_not_ge fun h ↦ hx (Real.smoothTransition.zero_of_nonpos h)
  constructor <;> nlinarith

lemma exists_knob_far (b : ℝ) : ∃ h : Knob, ∀ t, |t| ≤ b → h.curve t = 0 := by
  obtain ⟨p,hp,hy,hs⟩ := exists_profile_nhds (2 * Real.cosh (|b|+1))
    (Ioi_mem_nhds (mul_lt_mul_of_pos_left
      (Real.cosh_lt_cosh.2 (show |b| < _ by rw [abs_of_pos (by positivity : 0 < |b|+1)]; linarith))
      (by norm_num)))
  have hw : 0 ≤ p.wave := fun t ↦ hp (2 * Real.cosh t)
  have hi : 0 < ∫ t, p.wave t :=
    integral_pos_of_integrable_nonneg_nonzero p.wave_smooth.continuous
      (p.wave_smooth.continuous.integrable_of_hasCompactSupport p.wave_compact)
      hw (x := |b|+1) hy.ne'
  obtain ⟨r,hr⟩ := p.exists_odd
  obtain ⟨c,hc⟩ := p.exists_complex
  obtain ⟨k,hk,-⟩ :=
    p.exists_knob_scaled hr hc hw (inv_pos.2 hi).le (inv_mul_cancel₀ hi.ne')
  refine ⟨k, fun t ht ↦ ?_⟩
  have hc := Real.cosh_le_cosh.2 (ht.trans (le_abs_self b))
  have hz : p.wave t = 0 := by
    by_contra hn
    have hlo := hs _ hn
    rw [mem_Ioi] at hlo
    linarith
  rw [hk, hz, mul_zero]

end Profile

theorem knobs_exist : Nonempty Knob :=
  ⟨(Profile.exists_knob_far 0).choose⟩

/-- Given a bound, there's a knob whose curve can also be shifted
(with symmetrization) by any amount up to this bound. -/
theorem exists_knob_shift (b : ℝ) :
    ∃ h : Knob, ∀ s : ℝ, |s| ≤ b → ∃ k : Knob,
      ∀ t, k.curve t = (h.curve (t+s) + h.curve (t-s)) / 2 := by
  obtain ⟨h, hz⟩ := Profile.exists_knob_far (1 + b)
  refine ⟨h, fun s hs ↦ ?_⟩
  let f := fun t ↦ (h.curve (t+s) + h.curve (t-s)) / 2
  have he : f.Even := by
    intro t
    dsimp [f]
    rw [show -t+s=-(t-s) by ring, show -t-s=-(t+s) by ring, h.curve_even,
      h.curve_even, add_comm]
  have hfz : ∀ t, |t| ≤ 1 → f t = 0 := by
    intro t ht
    dsimp [f]
    rw [hz _ ((abs_add_le _ _).trans (add_le_add ht hs)), sub_eq_add_neg,
      hz _ ((abs_add_le _ _).trans (add_le_add ht (by simpa))), add_zero, zero_div]
  have htail : ∀ᶠ t in atTop, f t = 0 := by
    obtain ⟨a,ha⟩ := h.curve_compact.isCompact.bddAbove
    have hu (u : ℝ) (hu : a < u) : h.curve u = 0 := by
      by_contra hn
      exact hu.not_ge (ha (subset_tsupport _ hn))
    filter_upwards [eventually_gt_atTop (a+b)] with t ht
    rw [abs_le] at hs
    dsimp [f]
    rw [hu (t+s) (by linarith), hu (t-s) (by linarith), add_zero, zero_div]
  obtain ⟨p, hw⟩ := Profile.exists_wave
    (((h.curve_smooth.comp (by fun_prop)).add
      (h.curve_smooth.comp (by fun_prop))).div_const _) he hfz htail
  have hp : 0 ≤ p.wave := by
    rw [hw]
    exact fun t ↦ div_nonneg (add_nonneg (h.curve_nonneg _) (h.curve_nonneg _)) (by norm_num)
  have hn : (∫ t, p.wave t) = 1 := by
    have hi : Integrable h.curve :=
      h.curve_smooth.continuous.integrable_of_hasCompactSupport h.curve_compact
    rw [hw]
    simp only [Function.comp_apply, sub_eq_add_neg]
    rw [integral_div, integral_add (hi.comp_add_right _) (hi.comp_add_right _),
      integral_add_right_eq_self, integral_add_right_eq_self, h.curve_one]
    norm_num
  obtain ⟨k, hk⟩ := p.exists_knob hp hn
  exact ⟨k, congrFun (hk.trans hw)⟩

end Arch
end OAI.NumberTheory.RankCircuits.LT
