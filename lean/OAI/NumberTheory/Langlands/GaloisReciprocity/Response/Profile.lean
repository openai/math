module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Logarithmic cost profiles

The one-variable real analysis of the singleton response calculus.
In particular, the large-wire (small strength) limit and calibration via
duplication and complementation inequalities of defects.

Here `f` denotes cost in *log* coordinate. `cost a` is the same (with a
normalizing shift) in the *variance* coordinate, a squared wire length.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Response

open Real Set Filter
open scoped Topology

def variance (t : ℝ) : ℝ := exp (2 * t)

def scale (a : ℝ) : ℝ := Real.log a / 2

variable {a b t s : ℝ}

lemma variance_pos (t : ℝ) : 0 < variance t := exp_pos _

lemma sq_exp (t : ℝ) : exp t ^ 2 = variance t := by rw [variance, two_mul, exp_add, sq]

@[simp] lemma variance_zero : variance 0 = 1 := by simp [variance]

lemma variance_add (t s : ℝ) : variance (t + s) = variance t * variance s := by
  simp only [variance, mul_add, exp_add]

lemma variance_neg (t : ℝ) : variance (-t) = (variance t)⁻¹ := by
  simp only [variance, mul_neg, exp_neg]

@[simp] lemma scale_one : scale 1 = 0 := by simp [scale]

@[simp] lemma scale_variance (t : ℝ) : scale (variance t) = t := by
  unfold scale variance
  rw [log_exp]
  ring

lemma variance_scale (ha : 0 < a) : variance (scale a) = a := by
  unfold variance scale
  rw [show 2 * (log a / 2) = log a by ring, exp_log ha]

lemma scale_mul (ha : 0 < a) (hb : 0 < b) : scale (a * b) = scale a + scale b := by
  rw [scale, log_mul ha.ne' hb.ne', add_div]
  rfl

@[fun_prop] lemma continuousAt_scale (ha : 0 < a) : ContinuousAt scale a :=
  (continuousAt_log ha.ne').div_const _

lemma tendsto_variance : Tendsto variance atTop atTop :=
  tendsto_exp_atTop.comp <| tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)

lemma tendsto_variance_neg : Tendsto (fun t ↦ variance (-t)) atTop (𝓝 0) := by
  simp only [variance_neg]
  exact tendsto_variance.inv_tendsto_atTop

lemma scale_add_nonneg (ha : 0 < a) (hb : 0 ≤ b) : scale a ≤ scale (a + b) :=
  div_le_div_of_nonneg_right (Real.log_le_log ha (by linarith)) (by norm_num)

lemma scale_le (ha : 0 < a) (hb : 0 < b) :
    scale b - scale a ≤ (b - a) / (2 * a) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [log_div hb.ne' ha.ne'] at h
  unfold scale
  calc
    _ ≤ (b / a - 1) / 2 := by linarith
    _ = _ := by field_simp

lemma incr_eq {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t, ∃ d, HasDerivWithinAt f d (Iic t) t ∧ HasDerivWithinAt g d (Iic t) t)
    (a b : ℝ) : f b - f a = g b - g a := by
  let k (x : ℝ) := f (-x) - g (-x)
  have hc : Continuous k := by unfold k; fun_prop
  have hk (x : ℝ) : HasDerivWithinAt k 0 (Ici x) x := by
    obtain ⟨d, h1, h2⟩ := h (-x)
    simpa using! ((h1.sub h2).comp x (h := (-·)) (s := Ici x)
      ((hasDerivAt_id' _).neg.hasDerivWithinAt) (fun y hy => show -y ≤ -x from neg_le_neg hy))
  have hl {x y} (h : x ≤ y) : k y = k x :=
    constant_of_has_deriv_right_zero (b := y) hc.continuousOn (fun x _ => hk x) y ⟨h, le_rfl⟩
  have : k (-a) = k (-b) := (le_total _ _).elim hl fun h => (hl h).symm
  simp only [k, neg_neg] at this
  linarith

lemma shape_deriv (a b : ℝ) (h : 0 < a + variance t * b) :
    HasDerivAt (fun u => scale (a + variance u * b))
      (variance t * b / (a + variance t * b)) t := by
  have h1 := ((((hasDerivAt_id' t).const_mul 2).exp.mul_const b).const_add a)
  unfold variance at *
  convert! (h1.log h.ne').div_const 2 using 1
  ring

lemma ideal_deriv (t : ℝ) :
    HasDerivAt (fun u => scale (1 + variance u))
      (variance t / (1 + variance t)) t := by
  simpa using shape_deriv 1 1 (t := t) (by linarith [variance_pos t])

structure Profile where
  f : ℝ → ℝ
  continuous : Continuous f
  anti : Antitone (fun t => f t - t)

attribute [fun_prop] Profile.continuous

namespace Profile

variable (p : Profile)

def Trace : Prop :=
  ∀ ⦃t s⦄, 0 < t → t ≤ s → p.f t - t - (p.f s - s) ≤ 1 / (2 * variance t)

def base : ℝ := ⨅ t, p.f t - t

def cost (a : ℝ) : ℝ := p.f (scale a) - p.base

def defect (a : ℝ) : ℝ := p.cost a - scale (1 + a)

def Sharp : Prop := ∀ ⦃a⦄, 0 < a → p.defect a = 0

@[fun_prop] lemma continuousAt_cost (ha : 0 < a) : ContinuousAt p.cost a :=
  (p.continuous.continuousAt.comp (continuousAt_scale ha)).sub continuousAt_const

lemma cost_deriv {d : ℝ} (hb : 0 ≤ b) (h : ∀ t, 0 < a + variance t * b)
    (hf : HasDerivWithinAt p.f d (Iic (scale (a + variance t * b)))
      (scale (a + variance t * b))) :
    HasDerivWithinAt (fun u => p.cost (a + variance u * b))
      (d * (variance t * b / (a + variance t * b))) (Iic t) t := by
  apply HasDerivWithinAt.sub_const
  refine hf.comp t (shape_deriv a b (h t)).hasDerivWithinAt ?_
  intro u (hu : u ≤ t)
  exact div_le_div_of_nonneg_right (log_le_log (h u)
    (by unfold variance; gcongr)) (by norm_num)

variable {p}

lemma Sharp.f_eq (h : p.Sharp) (t : ℝ) : p.f t = scale (1 + variance t) + p.base := by
  have hh := h (variance_pos t)
  rw [defect, cost, scale_variance] at hh
  linarith

lemma Sharp.deriv (h : p.Sharp) (t : ℝ) :
    HasDerivAt p.f (variance t / (1 + variance t)) t := by
  rw [funext h.f_eq]
  exact (ideal_deriv t).add_const _

private lemma trace_of_formula {c : ℝ} (h : ∀ t, p.f t = scale (1 + variance t) + c) :
    p.Trace := by
  intro t s _ _
  have h₁ := scale_le (variance_pos t) (add_pos one_pos (variance_pos t))
  rw [scale_variance, add_sub_cancel_right] at h₁
  have h₂ := scale_add_nonneg (variance_pos s) zero_le_one
  rw [scale_variance, add_comm] at h₂
  rw [h, h]
  linarith

lemma Sharp.trace (h : p.Sharp) : p.Trace := trace_of_formula h.f_eq

private lemma le_f (h : p.Trace) (ht : 0 < t) (s : ℝ) :
    p.f t - t - 1 / (2 * variance t) ≤ p.f s - s := by
  rcases le_total t s with hl|hl
  · linarith [h ht hl]
  · exact le_trans (sub_le_self _ (one_div_nonneg.mpr (by linarith [variance_pos t]))) (p.anti hl)

lemma Trace.scale_le_cost (h : p.Trace) (a : ℝ) : scale a ≤ p.cost a := by
  have hb : BddBelow (range fun t => p.f t - t) :=
    ⟨_, by rintro _ ⟨s, rfl⟩; exact le_f h one_pos s⟩
  rw [cost, base]
  linarith [ciInf_le hb (scale a)]

lemma Trace.cost_le (h : p.Trace) (ha : 1 < a) :
    p.cost a - scale a ≤ 1 / (2 * a) := by
  have hh : p.f (scale a) - scale a - 1 / (2 * variance (scale a)) ≤ p.base :=
    le_ciInf (le_f h (div_pos (log_pos ha) (by norm_num)))
  rw [variance_scale (by linarith)] at hh
  rw [cost]
  linarith

lemma Trace.defect_le (h : p.Trace) (ha : 1 < a) :
    p.defect a ≤ 1 / (a + 1) ^ 2 := by
  have ha' : 0 < a := by linarith
  calc
    _ ≤ 1 / (2 * a) + (a - (1 + a)) / (2 * (1 + a)) := by
      rw [defect]
      linarith [h.cost_le ha, scale_le (add_pos one_pos ha') ha']
    _ = 1 / (2 * a * (a + 1)) := by field_simp; ring
    _ ≤ _ := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith

lemma Trace.cost_bound (h : p.Trace) (ha : 0 ≤ a) (hb : 1 < b) :
    p.cost (a + b) - scale b ≤ (1 + a) / (2 * b) := by
  have h1 := h.cost_le (a := a + b) (by linarith)
  have h2 := scale_le (a := b) (b := a + b) (by linarith) (by linarith)
  have h3 : 1 / (2 * (a + b)) ≤ 1 / (2 * b) := one_div_le_one_div_of_le (by linarith) (by linarith)
  rw [add_sub_cancel_right] at h2
  rw [add_div]
  linarith

lemma Trace.bound_var (h : p.Trace) (ha : 0 ≤ a) (hb : 0 < b) :
    ∀ᶠ r in atTop,
      let c := p.cost (a + variance r * b) - r - scale b
      0 ≤ c ∧ c ≤ (1 + a) / (2 * b) * variance (-r) := by
  filter_upwards [(tendsto_variance.atTop_mul_const hb).eventually (eventually_gt_atTop 1)]
    with r hr
  have h0 := variance_pos r
  have h1 := h.cost_bound ha (show 1 < variance r * b from hr)
  have h2 := scale_add_nonneg (mul_pos h0 hb) ha
  rw [add_comm] at h2
  rw [scale_mul h0 hb, scale_variance] at h1 h2
  dsimp only
  constructor
  · linarith [h.scale_le_cost (a + variance r * b)]
  · rw [variance_neg, show (1 + a) / (2 * b) * (variance r)⁻¹ =
      (1 + a) / (2 * (variance r * b)) by field_simp]
    linarith

lemma Trace.shrink (h : p.Trace) (ha : 0 ≤ a) (hb : 0 < b) :
    ∃ C, 0 < C ∧ ∀ᶠ r in atTop,
      p.cost (a + variance (r - 1) * b) - p.cost (a + variance r * b) ≤
      -1 + C * variance (-r) := by
  have h1 := variance_pos 1
  refine ⟨(1 + a) / (2 * b) * variance 1, by positivity, ?_⟩
  have l : Tendsto (fun r : ℝ => r - 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  filter_upwards [h.bound_var ha hb, l.eventually (h.bound_var ha hb)] with r h₁ h₂
  rw [mul_assoc, ← variance_add, show 1 + -r = -(r - 1) by ring]
  linarith [h₁.1, h₂.2]

lemma Trace.shrink' (h : p.Trace) (hb : 0 < b) :
    ∃ C, 0 < C ∧ ∀ᶠ r in atTop,
      p.cost (variance (r - 1) * b) - p.cost (variance r * b) ≤
      -1 + C * variance (-r) := by simpa only [zero_add] using h.shrink (le_refl 0) hb

lemma Trace.limit (h : p.Trace) (ha : 0 ≤ a) (hb : 0 < b) :
    Tendsto (fun r => p.cost (a + variance r * b) - r) atTop (𝓝 (scale b)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h := fun r => (1 + a) / (2 * b) * variance (-r) + scale b)
  · simpa using ((tendsto_variance_neg.const_mul ((1 + a) / (2 * b))).add_const (scale b))
  · exact (h.bound_var ha hb).mono fun _ hh => sub_nonneg.mp hh.1
  · exact (h.bound_var ha hb).mono fun _ hh => sub_le_iff_le_add.mp hh.2

lemma Trace.limit' (h : p.Trace) (hb : 0 < b) :
    Tendsto (fun r => p.cost (variance r * b) - r) atTop (𝓝 (scale b)) := by
  simpa only [zero_add] using h.limit (le_refl 0) hb

lemma sharp_of_deriv (h : ∀ t, HasDerivWithinAt p.f
    (variance t / (1 + variance t)) (Iic t) t) : p.Sharp := by
  let c := p.f 0 - scale (1 + variance 0)
  have hf (t) : p.f t = scale (1 + variance t) + c := by
    dsimp [c]
    linarith [incr_eq p.continuous (continuous_iff_continuousAt.mpr fun t =>
      (ideal_deriv t).continuousAt) (fun t => ⟨_, h t, (ideal_deriv t).hasDerivWithinAt⟩) 0 t]
  have ht := trace_of_formula hf
  have hlo : c ≤ p.base := by
    apply le_ciInf
    intro t
    rw [hf]
    have hp := scale_add_nonneg (variance_pos t) zero_le_one
    rw [scale_variance, add_comm] at hp
    linarith
  have hhi : p.base ≤ 0 + c := by
    apply ge_of_tendsto ((show Tendsto (fun t => 1 / (2 * variance t)) atTop (𝓝 0) by
      simpa only [one_div] using! (tendsto_variance.const_mul_atTop
        (by norm_num : (0 : ℝ) < 2)).inv_tendsto_atTop).add_const c)
    apply Eventually.of_forall
    intro t
    have hp := ht.scale_le_cost (variance t)
    rw [cost, scale_variance, hf] at hp
    have hq := scale_le (variance_pos t) (add_pos one_pos (variance_pos t))
    rw [scale_variance, add_sub_cancel_right] at hq
    linarith
  intro a ha
  rw [defect, cost, hf, variance_scale ha]
  linarith

/-- The scalar deficit in duplication. -/
def same (p : Profile) (a s t : ℝ) : ℝ :=
  p.defect (a + s ^ 2) + p.defect (a + t ^ 2) - p.defect a

/-- The scalar deficit in complementation. `p` takes the plus leg of
variance `a + s²`; `q` the center and minus leg of variance `a + t²`. -/
def mixed (p q : Profile) (a s t : ℝ) : ℝ :=
  q.defect a + p.defect (a + s ^ 2) - q.defect (a + t ^ 2)

def Dup (p : Profile) : Prop :=
  ∀ ⦃a s t⦄, 0 < a → s * t = 1 + a → 0 ≤ p.same a s t

def Opp (p q : Profile) : Prop :=
  ∀ ⦃a s t⦄, 0 < a → s * t = 1 + a → 0 ≤ p.mixed q a s t

lemma Dup.nonpos (hd : p.Dup) (ht : p.Trace) (ha : 0 < a) :
    p.defect a ≤ 0 := by
  let f (b) := p.defect b * (b + 1) ^ 2
  let S := f '' Ioi 1
  have hb : BddAbove S := by
    refine ⟨1, ?_⟩
    rintro _ ⟨b, (hb : 1 < b), rfl⟩
    exact (le_div_iff₀ (by nlinarith)).mp (ht.defect_le hb)
  have h (b) (hb' : 0 < b) : f b ≤ sSup S / 2 := by
    let s := Real.sqrt (1 + b)
    have hs : s ^ 2 = 1 + b := Real.sq_sqrt (by linarith)
    have h₀ := hd hb' (show s * s = _ by rwa [← sq])
    rw [same, hs] at h₀
    calc
      _ ≤ (2 * p.defect (b + (1 + b))) * (b + 1) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = f (b + (1 + b)) / 2 := by dsimp [f]; ring
      _ ≤ _ := by
        gcongr
        exact le_csSup hb ⟨_, show 1 < b + (1 + b) by linarith, rfl⟩
  have hsup : sSup S ≤ sSup S / 2 := by
    apply csSup_le (show S.Nonempty from nonempty_Ioi.image f)
    rintro _ ⟨b, (hb : 1 < b), rfl⟩
    apply h b
    linarith
  have hf : f a ≤ 0 := by linarith [h a ha]
  exact nonpos_of_mul_nonpos_left hf (by positivity)

theorem calibrate {q} (pt : p.Trace) (qt : q.Trace)
    (pd : p.Dup) (qd : q.Dup) (po : p.Opp q) (qo : q.Opp p) : p.Sharp := by
  intro a ha
  let s := Real.sqrt (1 + a)
  have hs : s * s = 1 + a := by rw [← sq]; exact Real.sq_sqrt (by linarith)
  have h1 := po ha hs
  have h2 := qo ha hs
  unfold mixed at *
  linarith [pd.nonpos pt ha, qd.nonpos qt ha]

lemma Trace.dup_leg (h : p.Trace) {l : ℝ} (ha : 0 < a) (hl : variance l * (1 + a) = a)
    (s : ℝ) :
    Tendsto (fun r => p.defect (a + s ^ 2) +
      (p.cost (variance r * (a + variance l * s ^ 2)) - p.cost (a + s ^ 2)) - r - l)
      atTop (𝓝 0) := by
  have hv := variance_pos l
  have hs : scale (a + variance l * s ^ 2) = l + scale (1 + (a + s ^ 2)) := by
    rw [show a + variance l * s ^ 2 = variance l * (1 + (a + s ^ 2)) by linarith only [hl],
      scale_mul hv (by positivity), scale_variance]
  have hh := (h.limit' (b := a + variance l * s ^ 2) (by positivity)).sub_const
    (l + scale (1 + (a + s ^ 2)))
  rw [hs, sub_self] at hh
  refine hh.congr' (Eventually.of_forall fun r => ?_)
  dsimp only [defect]
  ring

lemma Trace.dup_limit (h : p.Trace) {l : ℝ} (ha : 0 < a)
    (hl : variance l * (1 + a) = a) (s t : ℝ) :
    Tendsto (fun r => p.same a s t +
      (p.cost (variance r * (a + variance l * s ^ 2)) - p.cost (a + s ^ 2) +
       (p.cost (variance r * (a + variance l * t ^ 2)) - p.cost (a + t ^ 2)) -
       (p.cost (variance r * a) - p.cost a + (r + l))))
      atTop (𝓝 0) := by
  have hh := ((h.dup_leg ha hl s).add (h.dup_leg ha hl t)).sub (h.dup_leg ha hl 0)
  rw [add_zero, sub_self] at hh
  refine hh.congr' (Eventually.of_forall fun r => ?_)
  simp only [same, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
  ring

lemma Trace.opp_limit (h : p.Trace) (q : Profile) (ha : 0 < a) (hst : s * t = 1 + a) :
    Tendsto (fun r => p.mixed q a s t +
      (-r + (p.cost (a + variance r * s ^ 2) - p.cost (a + s ^ 2)) -
        (q.cost (a + variance (-r) * t ^ 2) - q.cost (a + t ^ 2))))
      atTop (𝓝 0) := by
  have hs : 0 < s ^ 2 := sq_pos_of_ne_zero (by intro h; rw [h, zero_mul] at hst; linarith)
  have ht : Tendsto (fun r => q.cost (a + variance (-r) * t ^ 2)) atTop (𝓝 (q.cost a)) := by
    apply (q.continuousAt_cost ha).tendsto.comp
    simpa using (tendsto_variance_neg.mul_const (t ^ 2)).const_add a
  have hh := ((h.limit ha.le hs).sub_const (scale (s ^ 2))).sub (ht.sub_const (q.cost a))
  rw [sub_self, sub_self, sub_self] at hh
  have hmul := scale_mul hs (show 0 < 1 + (a + t ^ 2) by positivity)
  rw [show s ^ 2 * (1 + (a + t ^ 2)) = (1 + a) * (1 + (a + s ^ 2)) by
    linarith only [congrArg (·^2) hst],
    scale_mul (by linarith) (by positivity)] at hmul
  refine hh.congr' (Eventually.of_forall fun r => ?_)
  dsimp only [mixed, defect]
  linarith only [hmul]

end Profile

end OAI.NumberTheory.Langlands.GaloisReciprocity.Response
