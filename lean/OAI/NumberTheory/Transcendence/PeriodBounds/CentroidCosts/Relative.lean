module

public import Mathlib.MeasureTheory.Function.L2Space
public import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.ConvexOrder
public import OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Metric

/-!
# Relative laws

ShiftedLattice formulas for `relative`, reflection, tails, support, scaling.
All on possibly incomplete books. We only need lattice, shifts and
integrability here; in particular, although convexity in strike
on priced CAT books already follows from `call_chord_le`
(`Schanuel.ShiftedLattice.Geodesic`), we'll use `call_sup_add_call_inf`
to get it without assuming CAT.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts
open MeasureTheory Filter Set Topology
open scoped ENNReal

open OAI.NumberTheory.Transcendence.Schanuel ShiftedLattice

lemma convex_mid {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ x y, 2 * f ((x+y)/2) ≤ f x + f y) : ConvexOn ℝ univ f := by
  refine ⟨convex_univ, ?_⟩
  intro a _ b _ u v hu hv huv
  simp only [smul_eq_mul]
  let l t := t * a + (1-t) * b
  let e t := f (l t) - (t * f a + (1-t) * f b)
  have key x y : 2 * e ((x+y)/2) ≤ e x + e y := by
    unfold e
    rw [show l ((x+y)/2) = (l x + l y)/2 by unfold l; ring]
    linear_combination h (l x) (l y)
  have tu : u ∈ Icc 0 1 := ⟨hu,by linarith⟩
  have c : Continuous e := by unfold e l; fun_prop
  obtain ⟨t,⟨t0,t1⟩,m⟩ := isCompact_Icc.exists_isMaxOn ⟨_, tu⟩ c.continuousOn
  rw [show v = 1-u by linarith, ← sub_nonpos]
  refine le_trans (m tu) ?_
  rcases le_total (2*t) 1 with q | q
  · have g := key 0 (2*t)
    rw [show (0+2*t)/2 = t by ring, show e 0 = 0 by simp [e,l]] at g
    linarith only [g, show e (2*t) ≤ e t from m ⟨by linarith,q⟩]
  · have g := key 1 (2*t-1)
    rw [show (1+(2*t-1))/2 = t by ring, show e 1 = 0 by simp [e,l]] at g
    linarith only [g, show e (2*t-1) ≤ e t from m ⟨by linarith,by linarith⟩]

variable {X : Type*} [Lattice X] [Book X]

lemma convex_call (x y : X) : ConvexOn ℝ univ (call x y) := by
  refine convex_mid (continuous_call ..) fun a b => ?_
  wlog h : a ≤ b generalizing a b
  · rw [add_comm a b, add_comm (call ..)]
    exact this b a (le_of_not_ge h)
  let r := (b - a) / 2
  have hr : 0 ≤ r := by unfold r; linarith
  have q := call_sup_add_call_inf x (shift x r) (shift y r) y ((a+b)/2)
  rw [sup_eq_right.mpr (le_shift x hr), sup_eq_left.mpr (le_shift y hr),
    inf_eq_left.mpr (le_shift x hr), inf_eq_right.mpr (le_shift y hr), call_shift,
    ← two_mul, call_shift_left, call_shift_right,
    show (a+b)/2 + r = b by unfold r; ring,
    show (a+b)/2 - r = a by unfold r; ring] at q
  exact q

section
variable [Light X]

lemma call_decay (x y : X) : Tendsto (call x y) atTop (𝓝 0) :=
  squeeze_zero (call_nonneg x y) (call_le_tail x y) (tendsto_tail x y)

lemma call_line (x y : X) :
    Tendsto (fun s => call x y s + s) atBot (𝓝 (vol y - vol x)) := by
  have t := ((call_decay y x).comp tendsto_neg_atBot_atTop).const_add (vol y - vol x)
  rw [add_zero] at t
  apply t.congr
  intro s
  rw [Function.comp_apply]
  have q := call_reflect x y s
  rw [vol_shift] at q
  linarith

lemma relative_spec (x y : X) :
    Integrable id (relative x y) ∧ curve (relative x y) = call x y :=
  Classical.epsilon_spec (exists_curve (convex_call x y) (call_decay x y) (call_line x y))

lemma integrable_relative (x y : X) : Integrable id (relative x y) :=
  (relative_spec x y).1

lemma curve_relative (x y : X) : curve (relative x y) = call x y :=
  (relative_spec x y).2

lemma eq_relative {x y : X} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : Integrable id μ) (e : curve μ = call x y) :
    μ = relative x y :=
  curve_inj h (integrable_relative x y) (e.trans (curve_relative x y).symm)

lemma relative_mean (x y : X) :
    (∫ z, z ∂(relative x y)) = vol y - vol x := by
  have q := tendsto_curve_add (integrable_relative x y)
  rw [curve_relative] at q
  exact tendsto_nhds_unique q (call_line x y)

lemma call_hasDerivWithinAt (x y : X) (s : ℝ) :
    HasDerivWithinAt (call x y) (-(relative x y).real (Ioi s)) (Ioi s) s := by
  rw [← curve_relative]
  exact curve_hasDerivWithinAt (integrable_relative x y) s

lemma relative_abs (x y : X) :
    (∫ z, |z| ∂(relative x y)) = gap x y + gap y x := by
  have p : (∫ z, z⁺ ∂(relative x y)) = gap y x := by
    simpa [curve] using congrFun (curve_relative x y) 0
  have i : Integrable (fun z => z) (relative x y) := integrable_relative x y
  rw [integral_abs_eq_two_mul_integral_posPart_sub_integral i, relative_mean, p]
  linarith only [gap_sub_gap x y]

lemma relative_neg (x y : X) : (relative x y).map Neg.neg = relative y x := by
  have : IsProbabilityMeasure ((relative x y).map Neg.neg) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  apply eq_relative (measurableEmbedding_neg.integrable_map_iff.mpr (integrable_relative x y).neg)
  funext t
  have h := curve_sub_reflect (integrable_relative x y) (-t)
  rw [neg_neg, curve_relative, relative_mean] at h
  have q := call_reflect x y (-t)
  rw [neg_neg, vol_shift] at q
  linarith only [h,q]

variable {x y : X} {r s : ℝ}

lemma relative_le_iff :
    (∀ᵐ z ∂(relative x y), z ≤ s) ↔ y ≤ shift x s := by
  rw [← curve_zero_iff (integrable_relative x y), curve_relative, call_eq_zero]

lemma relative_ge_iff :
    (∀ᵐ z ∂(relative x y), -s ≤ z) ↔ x ≤ shift y s := by
  rw [← relative_le_iff, ← relative_neg, ae_map_iff (by fun_prop) measurableSet_Ici]
  simp_rw [neg_le_neg_iff]

lemma relative_abs_iff :
    (∀ᵐ z ∂(relative x y), |z| ≤ s) ↔ Strip x y s := by
  simp_rw [abs_le]
  rw [eventually_and, relative_le_iff, relative_ge_iff]
  rfl

lemma relative_shift (x y : X) (a b : ℝ) :
    relative (shift x a) (shift y b) = (relative x y).map (· + (b - a)) := by
  have : IsProbabilityMeasure ((relative x y).map (· + (b - a))) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  symm
  refine eq_relative ((integrable_map_measure (by fun_prop) (by fun_prop)).mpr
    ((integrable_relative x y).add (integrable_const _))) ?_
  funext t
  rw [curve_map (by fun_prop), call_shift_right, call_shift_left, ← curve_relative]
  simp_rw [show ∀ z, z + (b-a) - t = z-(t-b+a) by intros; ring]
  rfl

lemma relative_shift_self (x : X) (a : ℝ) :
    relative x (shift x a) = Measure.dirac a := by
  symm
  apply eq_relative (integrable_dirac (by simp))
  funext t
  rw [curve, integral_dirac, call_shift_right, call_self, neg_sub]
  rfl

private lemma second (x y : X) (s : ℝ) :
    Integrable (fun z => (z - s)⁺ ^ 2) (relative x y) ∧
    (∫ z, (z - s)⁺ ^ 2 ∂(relative x y)) = tail x y s ^ 2 := by
  rw [tail_sq, ← curve_relative]
  apply second_excess (integrable_relative x y)
  rw [curve_relative]
  exact integrable_call_Ioi ..

lemma second_right (x y : X) (s : ℝ) :
    (∫ z, (z - s)⁺ ^ 2 ∂(relative x y)) = tail x y s ^ 2 :=
  (second x y s).2

private lemma both (x y : X) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun z => (|z| - s)⁺ ^ 2) (relative x y) ∧
    (∫ z, (|z| - s)⁺ ^ 2 ∂(relative x y)) = tail x y s ^ 2 + tail y x s ^ 2 := by
  have e z : (|z| - s)⁺ ^ 2 = (z - s)⁺ ^ 2 + (-z - s)⁺ ^ 2 := by
    rcases le_total z 0 with q | q
    · rw [abs_of_nonpos q, posPart_eq_zero.mpr (sub_nonpos.mpr (q.trans hs))]
      ring
    · rw [abs_of_nonneg q, posPart_eq_zero.mpr
        (sub_nonpos.mpr ((neg_nonpos.mpr q).trans hs))]
      ring
  obtain ⟨i,q⟩ := second x y s
  obtain ⟨j,p⟩ := second y x s
  rw [← relative_neg] at j p
  rw [measurableEmbedding_neg.integrable_map_iff] at j
  simp only [Function.comp_def] at j
  rw [measurableEmbedding_neg.integral_map] at p
  simp_rw [e]
  exact ⟨i.add j, by rw [integral_add i j, q, p]⟩

lemma second_tail (x y : X) (hs : 0 ≤ s) :
    (∫ z, (|z| - s)⁺ ^ 2 ∂(relative x y)) = tail x y s ^ 2 + tail y x s ^ 2 :=
  (both x y hs).2

lemma integrable_sq_relative (x y : X) :
    Integrable (fun z => z ^ 2) (relative x y) := by
  simpa using (both x y le_rfl).1

lemma memLp_relative (x y : X) :
    MemLp id 2 (relative x y) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  exact integrable_sq_relative x y

lemma tail_bound (x y : X) (hs : 0 ≤ s) :
    (∫ z in {z | 2*s ≤ |z|}, z^2 ∂(relative x y)) ≤
      4 * (tail x y s ^ 2 + tail y x s ^ 2) := by
  have h : MeasurableSet {z | 2*s ≤ |z|} := measurableSet_le (by fun_prop) (by fun_prop)
  rw [← second_tail x y hs, ← integral_const_mul, ← integral_indicator h]
  refine integral_mono ((integrable_sq_relative x y).indicator h)
    ((both x y hs).1.const_mul 4) (fun z => ?_)
  by_cases hz : z ∈ {z | 2*s ≤ |z|}
  · rw [indicator_of_mem hz]
    change 2*s ≤ |z| at hz
    change z^2 ≤ 4 * (|z|-s)⁺^2
    rw [← sq_abs z, show (4 : ℝ) = 2^2 by norm_num, ← mul_pow,
      posPart_eq_self.mpr (show 0 ≤ |z|-s by linarith)]
    gcongr
    linarith
  · rw [indicator_of_notMem hz]; positivity

omit [Light X] in
lemma relativeScaled_map (x y : X) (R : ℝ) :
    (relativeScaled x y R : Measure ℝ) = (relative x y).map (· / R) :=
  rfl

lemma memLp_relativeScaled (x y : X) (R : ℝ) :
    MemLp id 2 (relativeScaled x y R : Measure ℝ) := by
  rw [relativeScaled_map, memLp_map_measure_iff (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, id_eq, div_eq_mul_inv]
  exact (memLp_relative x y).mul_const _

end

lemma curve_map_div (μ : Measure ℝ) {R : ℝ} (h : 0 < R) (s : ℝ) :
    curve (μ.map (· / R)) s = curve μ (s * R) / R := by
  rw [curve_map (by fun_prop), curve, ← integral_div]
  congr 1
  funext z
  change max _ 0 = max _ 0 / R
  rw [← max_div_div_right h.le, zero_div, sub_div, mul_div_cancel_right₀ _ h.ne']

lemma curve_relativeScaled [Light X] (x y : X) {R : ℝ} (h : 0 < R) (s : ℝ) :
    curve (relativeScaled x y R) s = call x y (s * R) / R := by
  rw [relativeScaled_map, curve_map_div _ h, curve_relative]

lemma relativeScaled_neg [Light X] (x y : X) (R : ℝ) :
    (relativeScaled x y R : Measure ℝ).map Neg.neg = relativeScaled y x R := by
  rw [relativeScaled_map, relativeScaled_map, ← relative_neg x y,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, neg_div]

lemma scaled_tail_bound [Light X] (x y : X) {R s : ℝ} (h : 0 < R) (hs : 0 ≤ s) :
    (∫ z in {z | 2*s ≤ |z|}, z^2 ∂(relativeScaled x y R : Measure ℝ)) ≤
      4 * ((tail x y (s*R) / R)^2 + (tail y x (s*R) / R)^2) := by
  have hm : MeasurableSet {z | 2*s ≤ |z|} := measurableSet_le (by fun_prop) (by fun_prop)
  have e : (· / R) ⁻¹' {z | 2*s ≤ |z|} = {z | 2*(s*R) ≤ |z|} := by
    ext z
    simp [abs_div, abs_of_pos h, le_div_iff₀ h, mul_assoc]
  rw [relativeScaled_map, setIntegral_map hm (by fun_prop) (by fun_prop), e]
  simp_rw [div_pow]
  rw [integral_div, ← add_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (tail_bound x y (mul_nonneg hs h.le)) (sq_nonneg _)

variable [MetricSpace X] [Priced X]

lemma second_relative (x y : X) : (∫ z, z ^ 2 ∂(relative x y)) = dist x y ^ 2 := by
  rw [dist_sq_tail]
  simpa using second_tail x y le_rfl

lemma second_relativeScaled (x y : X) (R : ℝ) :
    (∫ z, z ^ 2 ∂(relativeScaled x y R : Measure ℝ)) = (dist x y / R)^2 := by
  rw [relativeScaled_map, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [div_pow, integral_div, second_relative]

lemma second_clip (x y : X) {s : ℝ} (hs : 0 ≤ s) :
    (∫ z, (|z| - s)⁺ ^ 2 ∂(relative x y)) = dist y (clip y x s) ^ 2 := by
  rw [dist_clip_sq y x hs, add_comm]
  exact second_tail x y hs
