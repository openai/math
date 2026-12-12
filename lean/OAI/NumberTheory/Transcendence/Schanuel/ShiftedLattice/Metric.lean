module

public import OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# ShiftedLattice geometry: metric

Integrating the calls produces the quadratic distance of §B3.
We handle unbounded presentations from the start and bypass
quantiles/convex order: a rescaled integral of the call triangle
inequality suffices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice

open MeasureTheory Set Filter Topology

variable {X : Type*} [Lattice X] [Book X]
variable {x y z w : X} {s t a b : ℝ}

theorem tail_nonneg (x y : X) (s : ℝ) : 0 ≤ tail x y s := Real.sqrt_nonneg _

theorem tail_sq (x y : X) (s : ℝ) :
    tail x y s ^ 2 = 2 * ∫ t in Ioi s, call x y t := by
  unfold tail
  exact Real.sq_sqrt (mul_nonneg (by norm_num) (integral_nonneg (call_nonneg x y)))

theorem tail_shift_left (x y : X) (s t : ℝ) :
    tail (shift x s) y t = tail x y (t + s) := by
  have h := (measurePreserving_add_right volume s).setIntegral_preimage_emb
    (measurableEmbedding_addRight s) (call x y) (Ioi (t+s))
  rw [show (· + s) ⁻¹' Ioi (t + s) = Ioi t by ext; simp] at h
  simp only [tail, call_shift_left, h]

theorem tail_shift_right (x y : X) (s t : ℝ) :
    tail x (shift y s) t = tail x y (t - s) := by
  rw [sub_eq_add_neg, ← tail_shift_left]
  simp only [tail, call_shift_right, call_shift_left, sub_eq_add_neg]

theorem tail_zero_of_le (h : y ≤ x) : tail x y 0 = 0 := by
  unfold tail
  rw [setIntegral_congr_fun measurableSet_Ioi
    (show EqOn (call x y) (fun _ => 0) (Ioi 0) from fun _ hs => call_of_le h (le_of_lt hs)),
    integral_zero, mul_zero, Real.sqrt_zero]

theorem tail_sup (x y : X) : tail x (x ⊔ y) 0 = tail x y 0 := by
  unfold tail
  rw [setIntegral_congr_fun measurableSet_Ioi
    (show EqOn (call x (x ⊔ y)) (call x y) (Ioi 0) from fun _ hs => call_sup _ _ (le_of_lt hs))]

theorem tail_inf (x y : X) : tail (x ⊓ y) y 0 = tail x y 0 := by
  unfold tail
  rw [setIntegral_congr_fun measurableSet_Ioi
    (show EqOn (call (x ⊓ y) y) (call x y) (Ioi 0) from fun _ hs => call_inf _ _ (le_of_lt hs))]

section light
variable [Light X]

theorem integrable_call_Ioi (x y : X) (s : ℝ) : IntegrableOn (call x y) (Ioi s) := by
  rcases le_total 0 s with hs|hs
  · exact (integrable_call x y).mono_set (Ioi_subset_Ioi hs)
  rw [← Ioc_union_Ioi_eq_Ioi hs]
  exact integrableOn_union.mpr
    ⟨((continuous_call x y).intervalIntegrable ..).1, integrable_call x y⟩

theorem tail_sq_sub (x y : X) (s t : ℝ) :
    tail x y s ^ 2 - tail x y t ^ 2 = 2 * ∫ u in s..t, call x y u := by
  rw [tail_sq, tail_sq, ← intervalIntegral.integral_interval_add_Ioi
    (integrable_call_Ioi x y s) (integrable_call_Ioi x y t)]
  ring

theorem tendsto_tail (x y : X) : Tendsto (tail x y) atTop (𝓝 0) := by
  have h := (intervalIntegral_tendsto_integral_Ioi 0 (integrable_call x y)
    tendsto_id).const_mul 2
  rw [← tail_sq] at h
  have g := h.const_sub (tail x y 0 ^ 2)
  simpa only [id_eq, ← tail_sq_sub, sub_sub_cancel, sub_self, Real.sqrt_sq (tail_nonneg ..),
    Real.sqrt_zero] using g.sqrt

theorem tail_sq_hasDerivAt (x y : X) (s : ℝ) :
    HasDerivAt (fun t => tail x y t ^ 2) (-(2 * call x y s)) s := by
  have hc := continuous_call x y
  have h := ((intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 s) (hc.stronglyMeasurableAtFilter ..)
    hc.continuousAt).const_mul 2).const_sub (tail x y 0 ^ 2)
  simpa only [← tail_sq_sub, sub_sub_cancel] using h

omit [Light X] in
theorem tail_sq_scaling (x y : X) (s : ℝ) (ha : 0 < a) :
    tail x y (a*s) ^ 2 / a = 2 * ∫ t in Ioi s, call x y (a*t) := by
  rw [tail_sq, integral_comp_mul_left_Ioi (call x y) s ha, smul_eq_mul]
  ring

theorem tail_sq_triangle_zero (x y z : X) (ha : 0 < a) (hb : 0 < b) :
    tail x z 0 ^ 2 / (a+b) ≤ tail x y 0 ^ 2 / a + tail y z 0 ^ 2 / b := by
  have hi (u v : X) {c : ℝ} (hc : 0 < c) :=
    (integrableOn_Ioi_comp_mul_left_iff (call u v) 0 hc).mpr (integrable_call_Ioi ..)
  have hs (u v : X) {c : ℝ} (hc : 0 < c) := tail_sq_scaling u v 0 hc
  simp only [mul_zero] at hs
  rw [hs x y ha, hs y z hb, hs x z (add_pos ha hb), ← mul_add,
    ← integral_add (hi x y ha) (hi y z hb)]
  refine mul_le_mul_of_nonneg_left
    (integral_mono (hi x z (add_pos ha hb)) ((hi x y ha).add (hi y z hb)) ?_)
    (by norm_num)
  intro t
  simp only [add_mul]
  exact call_triangle ..

theorem tail_sq_triangle (x y z : X) (s t : ℝ) (ha : 0 < a) (hb : 0 < b) :
    tail x z (s+t) ^ 2 / (a+b) ≤ tail x y s ^ 2 / a + tail y z t ^ 2 / b := by
  have h := tail_sq_triangle_zero (shift x s) y (shift z (-t)) ha hb
  rw [tail_shift_left, tail_shift_right, tail_shift_left, tail_shift_right] at h
  simpa only [zero_add, sub_neg_eq_add] using h

private theorem root_triangle {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : ∀ a b : ℝ, 0 < a → 0 < b → w ^ 2 / (a+b) ≤ u ^ 2 / a + v ^ 2 / b) :
    w ≤ u + v := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hi {x : ℝ} (hx : 0 ≤ x) : x ^ 2 / (x + ε/2) ≤ x + ε/2 := by
    rw [div_le_iff₀ (by positivity), ← sq]
    gcongr
    linarith
  have hw := (h _ _ (show 0 < u + ε/2 by positivity)
    (show 0 < v + ε/2 by positivity)).trans (add_le_add (hi hu) (hi hv))
  rw [div_le_iff₀ (by positivity)] at hw
  nlinarith only [hw, show 0 ≤ u + v + ε by positivity]

theorem tail_triangle (x y z : X) (s t : ℝ) :
    tail x z (s+t) ≤ tail x y s + tail y z t :=
  root_triangle (tail_nonneg ..) (tail_nonneg ..) fun _ _ ha hb =>
    tail_sq_triangle _ _ _ _ _ ha hb

end light

def callDist (x y : X) : ℝ := √(tail x y 0 ^ 2 + tail y x 0 ^ 2)

theorem callDist_nonneg (x y : X) : 0 ≤ callDist x y := Real.sqrt_nonneg _

theorem callDist_sq (x y : X) :
    callDist x y ^ 2 = tail x y 0 ^ 2 + tail y x 0 ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem callDist_comm (x y : X) : callDist x y = callDist y x :=
  congrArg Real.sqrt (add_comm ..)

theorem tail_le_callDist (x y : X) : tail x y 0 ≤ callDist x y :=
  Real.le_sqrt_of_sq_le (by simp [sq_nonneg])

section light

variable [Light X]

theorem callDist_triangle (x y z : X) :
    callDist x z ≤ callDist x y + callDist y z := by
  refine root_triangle (callDist_nonneg ..) (callDist_nonneg ..) fun a b ha hb => ?_
  have h := tail_sq_triangle_zero z y x hb ha
  rw [add_comm b] at h
  simp only [callDist_sq, add_div]
  linarith only [h, tail_sq_triangle_zero x y z ha hb]

theorem callDist_shift (x y : X) (s : ℝ) :
    callDist (shift x s) y ^ 2 = callDist x y ^ 2 + 2*s*(vol x - vol y) + s^2 := by
  rw [callDist_sq, tail_shift_left, tail_shift_right, zero_add, zero_sub, callDist_sq]
  have h : (∫ u in (0:ℝ)..s, call x y u - call y x (-u)) =
      ∫ u in (0:ℝ)..s, (vol y - vol x) - u := by
    simp only [call_reflect, vol_shift, sub_add_eq_sub_sub]
  rw [intervalIntegral.integral_sub
        ((continuous_call ..).intervalIntegrable ..)
        ((show Continuous (fun u => call y x (-u)) from
          (continuous_call ..).comp continuous_neg).intervalIntegrable ..),
      intervalIntegral.integral_comp_neg, neg_zero,
      intervalIntegral.integral_sub (intervalIntegrable_const)
        (continuous_id'.intervalIntegrable ..),
      integral_id, intervalIntegral.integral_const, smul_eq_mul] at h
  linarith only [h, tail_sq_sub x y 0 s, tail_sq_sub y x (-s) 0]

private theorem vol_sq_le (x y : X) :
    (vol x - vol y)^2 ≤ callDist x y ^ 2 := by
  linarith only [callDist_shift x y (vol y - vol x),
    sq_nonneg (callDist (shift x (vol y - vol x)) y)]

theorem gap_le_tail (x y : X) : gap x y ≤ tail y x 0 := by
  refine le_of_sq_le_sq ?_ (tail_nonneg ..)
  unfold gap
  rw [sup_comm]
  apply (vol_sq_le ..).trans
  rw [callDist_sq, tail_zero_of_le le_sup_left, tail_sup, zero_pow (by decide), zero_add]

theorem call_le_tail (x y : X) (s : ℝ) : call x y s ≤ tail x y s := by
  simpa only [call, tail_shift_left, zero_add] using gap_le_tail y (shift x s)

@[implicit_reducible] def metric (X : Type*) [Lattice X] [Book X] [Light X] : MetricSpace X where
  dist := callDist
  dist_self x := by
    rw [callDist, tail_zero_of_le le_rfl]
    norm_num
  dist_comm := callDist_comm
  dist_triangle := callDist_triangle
  eq_of_dist_eq_zero {x y} h := by
    change callDist x y = 0 at h
    exact le_antisymm
      (gap_le_zero.mp (((gap_le_tail x y).trans (tail_le_callDist y x)).trans
        ((callDist_comm ..).trans h).le))
      (gap_le_zero.mp (((gap_le_tail y x).trans (tail_le_callDist x y)).trans h.le))

theorem priced_metric : letI := metric X; Priced X := by
  let := metric X
  constructor
  intro x y
  rw [integral_add (integrable_call ..) (integrable_call ..), mul_add, ← tail_sq, ← tail_sq]
  exact callDist_sq ..

end light

section priced

variable [MetricSpace X] [Priced X]

theorem dist_sq_tail (x y : X) :
    dist x y ^ 2 = tail x y 0 ^ 2 + tail y x 0 ^ 2 := by
  rw [Priced.dist_sq, integral_add (integrable_call ..) (integrable_call ..), mul_add,
      tail_sq, tail_sq]

theorem callDist_eq (x y : X) : callDist x y = dist x y := by
  rw [callDist, ← dist_sq_tail, Real.sqrt_sq dist_nonneg]

theorem tail_le_dist (x y : X) : tail x y 0 ≤ dist x y := by
  rw [← callDist_eq]
  exact tail_le_callDist ..

theorem gap_le_dist (x y : X) : gap x y ≤ dist x y := by
  rw [dist_comm]
  exact (gap_le_tail x y).trans (tail_le_dist y x)

theorem lipschitz_vol : LipschitzWith 1 (vol : X → ℝ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, NNReal.coe_one, one_mul]
  exact abs_sub_le_iff.mpr ⟨(vol_sub_le_gap ..).trans (gap_le_dist ..),
    (vol_sub_le_gap ..).trans ((gap_le_dist ..).trans (dist_comm y x).le)⟩

theorem abs_vol_sub_vol (x y : X) : |vol x - vol y| ≤ dist x y := by
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using lipschitz_vol.dist_le_mul x y

@[fun_prop] theorem continuous_vol : Continuous (vol : X → ℝ) :=
  lipschitz_vol.continuous

theorem dist_shift_sq (x y : X) (s : ℝ) :
    dist (shift x s) y ^ 2 = dist x y ^ 2 + 2*s*(vol x - vol y) + s^2 := by
  simpa only [callDist_eq] using callDist_shift x y s

theorem dist_shift_self (x : X) (s : ℝ) : dist (shift x s) x = |s| := by
  have h : dist (shift x s) x ^ 2 = s^2 := by simp [dist_shift_sq]
  rw [← Real.sqrt_sq_eq_abs, ← h, Real.sqrt_sq dist_nonneg]

@[simp] theorem dist_shift (x y : X) (s : ℝ) :
    dist (shift x s) (shift y s) = dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, Priced.dist_sq, Priced.dist_sq]
  simp only [call_shift]

theorem dist_shift_left (x : X) (s t : ℝ) :
    dist (shift x s) (shift x t) = dist s t := by
  rw [← dist_shift _ _ (-t), shift_neg_cancel, shift_shift, dist_shift_self, Real.dist_eq,
    sub_eq_add_neg]

theorem dist_shift_le (x y : X) (s t : ℝ) :
    dist (shift x s) (shift y t) ≤ dist x y + dist s t :=
  (dist_triangle _ (shift y s) _).trans (by rw [dist_shift, dist_shift_left])

theorem dist_of_le (h : x ≤ y) : dist x y = tail x y 0 := by
  rw [← sq_eq_sq₀ dist_nonneg (tail_nonneg ..), dist_sq_tail, tail_zero_of_le h]
  ring

theorem tail_zero_eq_dist_sup (x y : X) : tail x y 0 = dist x (x ⊔ y) := by
  rw [dist_of_le le_sup_left, tail_sup]

theorem tail_zero_eq_dist_inf (x y : X) : tail x y 0 = dist (x ⊓ y) y := by
  rw [dist_of_le inf_le_right, tail_inf]

/-- Simultaneous sorting is nonexpanding. -/
theorem dist_sup_inf_le (x y z w : X) :
    dist (x ⊔ y) (z ⊔ w) ^ 2 + dist (x ⊓ y) (z ⊓ w) ^ 2 ≤
    dist x z ^ 2 + dist y w ^ 2 := by
  simp only [Priced.dist_sq]
  have hi (x y : X) : Integrable (fun s => call x y s + call y x s)
      (volume.restrict (Ioi 0)) :=
    (integrable_call ..).add (integrable_call ..)
  rw [← mul_add, ← mul_add,
    ← integral_add (hi ..) (hi ..), ← integral_add (hi ..) (hi ..)]
  refine mul_le_mul_of_nonneg_left
    (integral_mono ((hi ..).add (hi ..)) ((hi ..).add (hi ..)) ?_) (by norm_num)
  intro s
  linarith only [call_sup_add_call_inf x y z w s, call_sup_add_call_inf z w x y s]

theorem dist_inf_sup (x y : X) :
    dist (x ⊓ y) (x ⊔ y) = dist x y := by
  rw [dist_of_le (inf_le_left.trans le_sup_left),
      ← sq_eq_sq₀ (tail_nonneg ..) dist_nonneg, tail_sq, Priced.dist_sq]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun _ hs => call_inf_sup x y (le_of_lt hs)

theorem dist_sup_le (x y z w : X) :
    dist (x ⊔ y) (z ⊔ w) ≤ dist x z + dist y w := by
  refine le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans
    ((dist_sup_inf_le x y z w).trans ?_)) (by positivity)
  rw [add_sq]
  gcongr; exact le_add_of_nonneg_right (by positivity)

theorem dist_inf_le (x y z w : X) :
    dist (x ⊓ y) (z ⊓ w) ≤ dist x z + dist y w := by
  refine le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans
    ((dist_sup_inf_le x y z w).trans ?_)) (by positivity)
  rw [add_sq]
  gcongr; exact le_add_of_nonneg_right (by positivity)

theorem dist_clip_le (x y z w : X) (s t : ℝ) :
    dist (clip x y s) (clip z w t) ≤ dist x z + 2 * (dist y w + dist s t) := by
  rw [two_mul, ← add_assoc]
  exact (dist_sup_le ..).trans (add_le_add
    ((dist_inf_le ..).trans (add_le_add le_rfl (dist_shift_le ..)))
    ((dist_shift_le ..).trans (by rw [dist_neg_neg])))

theorem dist_clip_sq (x y : X) (hs : 0 ≤ s) :
    dist x (clip x y s) ^ 2 = tail x y s ^ 2 + tail y x s ^ 2 := by
  have h (x y : X) : tail x y s ^ 2 = 2 * ∫ t in Ioi 0, call x y (t+s) := by
    simpa only [tail_shift_left, zero_add, call_shift_left] using tail_sq (shift x s) y 0
  rw [dist_sq_tail, tail_sq, tail_sq, h, h]
  congr 2
  · exact setIntegral_congr_fun measurableSet_Ioi fun _ ht => call_clip_right x y s (le_of_lt ht)
  · exact setIntegral_congr_fun measurableSet_Ioi fun _ ht => call_clip_left x y hs (le_of_lt ht)

theorem tendsto_clip (x y : X) : Tendsto (clip x y) atTop (𝓝 x) := by
  have h := (((tendsto_tail x y).pow 2).add ((tendsto_tail y x).pow 2)).sqrt
  norm_num at h
  rw [tendsto_iff_dist_tendsto_zero]
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  rw [← dist_clip_sq x y hs, Real.sqrt_sq dist_nonneg, dist_comm]

/-- Increasing differences. -/
theorem sq_sub_mono (hxy : x ≤ y) :
    Monotone (fun z => dist x z ^ 2 - dist y z ^ 2) := by
  intro z w hzw
  have h := dist_sup_inf_le x y w z
  rw [sup_eq_right.mpr hxy, sup_eq_left.mpr hzw, inf_eq_left.mpr hxy,
      inf_eq_right.mpr hzw] at h
  linarith only [h]

theorem sq_sub_le (hxy : x ≤ y) (hzw : z ≤ shift w s) :
    dist x z ^ 2 - dist y z ^ 2 ≤
    dist x w ^ 2 - dist y w ^ 2 + 2*s*(vol y - vol x) := by
  have h : _ ≤ dist x (shift w s) ^ 2 - dist y (shift w s) ^ 2 := sq_sub_mono hxy hzw
  apply h.trans
  rw [dist_comm x, dist_comm y, dist_shift_sq, dist_shift_sq, dist_comm w x, dist_comm w y]
  exact le_of_eq (by ring)

theorem Strip.sq_sub (h : Strip z w s) (x y : X) :
    dist x z ^ 2 - dist y z ^ 2 ≤
    dist x w ^ 2 - dist y w ^ 2 + 2*s*(gap x y + gap y x) := by
  have hxy : x ≤ x ⊔ y := le_sup_left
  have hyx : y ≤ x ⊔ y := le_sup_right
  rw [gap, gap, sup_comm y]
  linarith only [sq_sub_le hxy h.1, sq_sub_le hyx h.2]

theorem Strip.dist_sq_le (h : Strip x y s) :
    dist x y ^ 2 ≤ s * (gap x y + gap y x) := by
  have h := h.symm.sq_sub x y
  rw [dist_self, dist_self, dist_comm y] at h
  linarith only [h]

theorem gap_add_gap_le_dist (x y : X) : gap x y + gap y x ≤ dist x y := by
  rw [gap, gap_eq_inf, inf_comm, sub_add_sub_cancel, ← dist_inf_sup,
      dist_comm]
  exact (le_abs_self _).trans (abs_vol_sub_vol ..)

theorem Strip.dist_le (h : Strip x y s) : dist x y ≤ s := by
  have h' := h.dist_sq_le.trans
    (mul_le_mul_of_nonneg_left (gap_add_gap_le_dist ..) h.nonneg)
  nlinarith only [h', h.nonneg]

theorem dist_gap_le (x y z w : X) :
    dist (gap x y) (gap z w) ≤ dist x z + dist y w := by
  rw [Real.dist_eq, abs_sub_le_iff]
  constructor
  · linarith only [gap_triangle x z y, gap_triangle z w y, gap_le_dist x z,
      gap_le_dist w y, dist_comm y w]
  · linarith only [gap_triangle z x w, gap_triangle x y w, gap_le_dist z x,
      gap_le_dist y w, dist_comm x z]

theorem dist_call_le (x y z w : X) (s t : ℝ) :
    dist (call x y s) (call z w t) ≤ dist x z + dist y w + dist s t := by
  apply (dist_gap_le ..).trans
  linarith only [dist_shift_le x z s t]

theorem dist_tail_zero_le (x y z w : X) :
    dist (tail x y 0) (tail z w 0) ≤ dist x z + dist y w := by
  have h (x y z : X) : tail x z 0 ≤ tail x y 0 + tail y z 0 := by
    simpa only [add_zero] using tail_triangle x y z 0 0
  rw [Real.dist_eq, abs_sub_le_iff]
  constructor
  · linarith only [h x z y, h z w y, tail_le_dist x z,
      tail_le_dist w y, dist_comm y w]
  · linarith only [h z x w, h x y w, tail_le_dist z x,
      tail_le_dist y w, dist_comm x z]

theorem dist_tail_le (x y z w : X) (s t : ℝ) :
    dist (tail x y s) (tail z w t) ≤ dist x z + dist y w + dist s t := by
  have h := dist_tail_zero_le (shift x s) y (shift z t) w
  simp only [tail_shift_left, zero_add] at h
  linarith only [h, dist_shift_le x z s t]

private theorem lip₂ {A B C : Type*} [MetricSpace A] [MetricSpace B] [MetricSpace C]
    (f : A → B → C)
    (h : ∀ a b a' b', dist (f a b) (f a' b') ≤ dist a a' + dist b b') :
    LipschitzWith 2 (fun p : A × B => f p.1 p.2) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [Prod.dist_eq, NNReal.coe_ofNat, two_mul]
  exact (h ..).trans (add_le_add (le_max_left ..) (le_max_right ..))

theorem lipschitz_sup : LipschitzWith 2 (fun p : X × X => p.1 ⊔ p.2) :=
  lip₂ _ dist_sup_le

theorem lipschitz_inf : LipschitzWith 2 (fun p : X × X => p.1 ⊓ p.2) :=
  lip₂ _ dist_inf_le

theorem lipschitz_gap : LipschitzWith 2 (fun p : X × X => gap p.1 p.2) :=
  lip₂ _ dist_gap_le

theorem lipschitz_shift : LipschitzWith 2 (fun p : X × ℝ => shift p.1 p.2) :=
  lip₂ _ fun _ _ _ _ => dist_shift_le ..

theorem topologicalLattice : TopologicalLattice X where
  continuous_sup := lipschitz_sup.continuous
  continuous_inf := lipschitz_inf.continuous

variable {A : Type*} [TopologicalSpace A] {f g : A → X} {r : A → ℝ}

@[fun_prop] theorem continuous_shift_comp (hf : Continuous f) (hr : Continuous r) :
    Continuous fun a => shift (f a) (r a) :=
  lipschitz_shift.continuous.comp (hf.prodMk hr)

@[fun_prop] theorem continuous_gap_comp (hf : Continuous f) (hg : Continuous g) :
    Continuous fun a => gap (f a) (g a) :=
  lipschitz_gap.continuous.comp (hf.prodMk hg)

@[fun_prop] theorem continuous_call_comp (hf : Continuous f) (hg : Continuous g)
    (hr : Continuous r) : Continuous fun a => call (f a) (g a) (r a) :=
  continuous_gap_comp hg (continuous_shift_comp hf hr)

@[fun_prop] theorem continuous_clip_comp (hf : Continuous f) (hg : Continuous g)
    (hr : Continuous r) : Continuous fun a => clip (f a) (g a) (r a) := by
  let : TopologicalLattice X := topologicalLattice
  exact (hf.inf (continuous_shift_comp hg hr)).sup (continuous_shift_comp hg hr.neg)

@[fun_prop] theorem continuous_tail_comp (hf : Continuous f) (hg : Continuous g)
    (hr : Continuous r) : Continuous fun a => tail (f a) (g a) (r a) := by
  let : TopologicalLattice X := topologicalLattice
  have h (x y : X) (s : ℝ) : tail x y s = dist (shift x s) (shift x s ⊔ y) := by
    rw [← tail_zero_eq_dist_sup, tail_shift_left, zero_add]
  simp only [h]
  exact (continuous_shift_comp hf hr).dist ((continuous_shift_comp hf hr).sup hg)

end priced

/-- Identify a proposed tail from finite interval formulas. -/
theorem identify_tail_sq (x y : X) (T : ℝ → ℝ)
    (hdiff : ∀ s t, T s ^ 2 - T t ^ 2 = 2 * ∫ u in s..t, call x y u)
    (hlim : Tendsto T atTop (𝓝 0)) (s : ℝ) :
    IntegrableOn (call x y) (Ioi s) ∧ tail x y s ^ 2 = T s ^ 2 := by
  have hi : IntegrableOn (call x y) (Ioi s) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (T s ^ 2 / 2) s
      (fun t => ((continuous_call ..).intervalIntegrable s t).1) tendsto_id ?_
    simp only [Real.norm_eq_abs, abs_of_nonneg (call_nonneg ..)]
    exact Eventually.of_forall fun t => by linarith only [hdiff s t, sq_nonneg (T t)]
  refine ⟨hi, ?_⟩
  have h := (intervalIntegral_tendsto_integral_Ioi s hi tendsto_id).const_mul 2
  simp only [id_eq, ← tail_sq, ← hdiff] at h
  have h' := (hlim.pow 2).const_sub (T s ^ 2)
  rw [zero_pow (by decide), sub_zero] at h'
  exact tendsto_nhds_unique h h'

theorem Priced.mk' [MetricSpace X] (T : X → X → ℝ → ℝ)
    (hdiff : ∀ x y s t, T x y s ^ 2 - T x y t ^ 2 = 2 * ∫ u in s..t, call x y u)
    (hlim : ∀ x y, Tendsto (T x y) atTop (𝓝 0))
    (hdist : ∀ x y, dist x y ^ 2 = T x y 0 ^ 2 + T y x 0 ^ 2) :
    Priced X := by
  have h (x y : X) := identify_tail_sq x y _ (hdiff x y) (hlim x y) 0
  have : Light X := ⟨fun x y => (h x y).1⟩
  constructor
  intro x y
  rw [hdist, ← (h x y).2, ← (h y x).2, tail_sq, tail_sq, integral_add (h x y).1 (h y x).1, mul_add]

end OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice
