module

import Mathlib.Analysis.SpecialFunctions.Sqrt
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatSquaredDistance

/-!
# Exponential radial barriers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

variable {k : Kind}

def haze : Kind → ℝ → ℝ
  | .flat => fun z => Real.sqrt (1 + 4*z) - 1
  | .hyp => fun z => Real.log (1 + 2*z)

def soft (q x : k.Plane) := haze k (gauge q x)
def halo (q : k.Plane) (a : ℝ) (x : k.Plane) := Real.exp (a * soft q x)
def rate (a : ℝ) := 2 * a + a^2

lemma rate_nonneg {a} (ha : 0 ≤ a) : 0 ≤ rate a := by unfold rate; positivity

lemma smoothGauge_smooth {z : ℝ} (hz : 0 ≤ z) (k) : ContDiffAt ℝ 2 (haze k) z := by
  cases k <;> unfold haze <;> fun_prop (disch := positivity)

def mist : Kind → ℝ → ℝ
  | .flat => fun z => Real.sqrt (1 + 4*z)
  | .hyp => fun z => 1 + 2*z

lemma smoothGauge_deriv {z : ℝ} (hz : 0 ≤ z) (k) :
    deriv (haze k) z = 2 / mist k z ∧ deriv (deriv (haze k)) z ≤ 0 := by
  have ha (z : ℝ) (hz : -(1/4) < z) : deriv (haze k) z = 2 / mist k z := by
    cases k
    · have d := ((((hasDerivAt_id' z).const_mul 4).const_add 1).sqrt
        (by dsimp; linarith)).sub_const 1
      unfold haze mist
      rw [d.deriv]
      ring
    · unfold haze mist
      simpa using ((((hasDerivAt_id' z).const_mul 2).const_add 1).log
        (by dsimp; linarith)).deriv
  have hz' : -(1/4) < z := by linarith
  refine ⟨ha z hz', ?_⟩
  have anti : AntitoneOn (deriv (haze k)) (Ioi (-(1/4))) := by
    intro x hx y hy h
    rw [ha _ hx, ha _ hy]
    rw [mem_Ioi] at hx
    apply div_le_div_of_nonneg_left (by norm_num)
    · cases k
      · exact Real.sqrt_pos.mpr (by linarith)
      · simp only [mist]; linarith
    cases k <;> simp only [mist] <;> gcongr
  rw [←derivWithin_of_mem_nhds (Ioi_mem_nhds hz')]
  exact anti.derivWithin_nonpos

lemma gaugeFactor_est {z} (hz : 0 ≤ z) (k) :
    0 < mist k z ∧ 1 + 2 * curv k * z ≤ mist k z ∧
    4 * (z * (1 + curv k * z)) ≤ mist k z ^ 2 := by
  cases k <;> simp [mist,curv,Real.sq_sqrt (show 0 ≤ 1 + 4*z by positivity)]
  · exact ⟨by positivity, by linarith⟩
  · exact ⟨by positivity, by linarith⟩

namespace Face
variable (m : Face k)

lemma soft_jet [Keel] (q x) :
    m.Nice (soft q) x ∧ m.lap (soft q) x ≤ 2 ∧ m.slope (soft q) x ≤ 1 := by
  have gz := gauge_nonneg q x
  have hf := m.nice_gauge q x
  have hs := smoothGauge_smooth gz k
  obtain ⟨mp,ml,mg⟩ := gaugeFactor_est gz k
  obtain ⟨hd,hd'⟩ := smoothGauge_deriv gz k
  rw [show soft q = haze k ∘ gauge q from rfl]
  refine ⟨(lap_comp hf hs).1, ?_, ?_⟩
  · rw [(lap_comp hf hs).2, (m.jets q x).1, hd]
    have nn : 0 ≤ m.slope (gauge q) x :=
      div_nonneg (sq_nonneg _) (m.w_pos (m.sch x)).le
    apply (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos nn hd')).trans
    rw [←mul_div_assoc, div_le_iff₀ mp]
    linarith
  · rw [slope_comp hf hs, (m.jets q x).2, hd,
      div_pow, div_mul_eq_mul_div, div_le_one (by positivity)]
    linarith

lemma radialWeight_jet [Keel] (q x) {a} (ha : 0 ≤ a) :
    m.Nice (halo q a) x ∧ m.lap (halo q a) x ≤ rate a * halo q a x := by
  let φ := fun z => Real.exp (a*z)
  have h (z) : HasDerivAt φ (φ z * a) z := by
    simpa [φ] using ((hasDerivAt_id' z).const_mul a).exp
  have hφ : deriv φ = fun z => φ z * a := funext fun z => (h z).deriv
  rw [show halo q a = φ ∘ soft q from rfl]
  obtain ⟨hn,hl,hs⟩ := m.soft_jet q x
  have c := lap_comp hn (φ := φ) (by unfold φ; fun_prop)
  refine ⟨c.1,?_⟩
  rw [c.2, hφ, ((h _).mul_const a).deriv]
  have hp : 0 ≤ φ (soft q x) := (Real.exp_pos _).le
  exact (add_le_add (mul_le_mul_of_nonneg_right hl (by positivity))
    (mul_le_mul_of_nonneg_right hs (by positivity))).trans
      (by rw [Function.comp_apply,rate]; exact le_of_eq (by ring))
end Face

lemma soft_flat (q x : Kind.flat.Plane) :
    soft q x = Real.sqrt (1 + dist q x ^ 2) - 1 := by
  simp only [soft,haze,gauge,dial]
  rw [show 4 * (dist q x ^ 2 / 4) = dist q x ^ 2 from by ring]

lemma soft_hyp (q x : Kind.hyp.Plane) :
    soft q x = Real.log (Real.cosh (dist q x)) := by
  simp only [soft,haze,gauge,dial]
  exact congrArg _ (by ring)

@[simp] lemma soft_self (q : k.Plane) : soft q q = 0 := by
  cases k <;> simp [soft,haze]

lemma soft_nonneg (q x : k.Plane) : 0 ≤ soft q x := by
  cases k
  · rw [soft_flat]
    exact sub_nonneg.mpr (Real.le_sqrt_of_sq_le (by nlinarith))
  · rw [soft_hyp]
    exact Real.log_nonneg (Real.one_le_cosh _)

lemma soft_lower (q x : k.Plane) : dist q x ≤ soft q x + 1 := by
  cases k
  · rw [soft_flat,sub_add_cancel]
    exact Real.le_sqrt_of_sq_le (by linarith)
  · rw [soft_hyp, ←Real.exp_le_exp, Real.exp_add, Real.exp_log (Real.cosh_pos _)]
    apply le_trans (b := Real.cosh (dist q x) * 2)
    · rw [Real.cosh_eq]
      linarith [Real.exp_pos (-dist q x)]
    · exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1])
        (Real.cosh_pos _).le

lemma soft_shift (q x y : k.Plane) : soft q y ≤ soft q x + dist x y := by
  cases k
  · rw [soft_flat,soft_flat]
    have hp : 0 ≤ 1 + dist q x ^ 2 := by positivity
    rw [sub_le_iff_le_add, add_right_comm, sub_add_cancel,
      Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [add_sq, Real.sq_sqrt hp]
    have hd : dist q x ≤ Real.sqrt (1 + dist q x ^ 2) :=
      Real.le_sqrt_of_sq_le (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hd (dist_nonneg (x := x) (y := y)),
      pow_le_pow_left₀ dist_nonneg (dist_triangle q x y) 2]
  · rw [soft_hyp,soft_hyp, ← Real.exp_le_exp, Real.exp_add,
      Real.exp_log (Real.cosh_pos _), Real.exp_log (Real.cosh_pos _),
      Real.cosh_eq, Real.cosh_eq, div_mul_eq_mul_div, add_mul,
      ←Real.exp_add, ←Real.exp_add]
    gcongr
    · exact dist_triangle ..
    · linarith [dist_triangle q y x, dist_comm x y]

lemma halo_pos (q : k.Plane) (a) (x) : 0 < halo q a x := Real.exp_pos _

@[simp] lemma radialWeight_self (q : k.Plane) (a) : halo q a q = 1 := by simp [halo]

lemma radialWeight_one (q : k.Plane) {a} (ha : 0 ≤ a) (x) : 1 ≤ halo q a x :=
  Real.one_le_exp (mul_nonneg ha (soft_nonneg ..))

lemma radialWeight_mul (q : k.Plane) (a b) (x) : halo q (a+b) x = halo q a x * halo q b x := by
  simp [halo,add_mul,Real.exp_add]

lemma radialWeight_lower (q : k.Plane) {a} (ha : 0 ≤ a) (x) :
    Real.exp (a * dist q x) ≤ Real.exp a * halo q a x := by
  rw [halo, ←Real.exp_add, Real.exp_le_exp]
  nlinarith [soft_lower q x]

lemma radialWeight_shift (q : k.Plane) {a} (ha : 0 ≤ a) (x y) {r} (hr : dist x y ≤ r) :
    halo q a y ≤ halo q a x * Real.exp (a * r) := by
  rw [halo,halo, ← Real.exp_add, Real.exp_le_exp, ← mul_add]
  exact mul_le_mul_of_nonneg_left ((soft_shift q x y).trans (by gcongr)) ha

lemma radialWeight_two (q x : k.Plane) : 1 + dist q x ^ 2 ≤ halo q 2 x := by
  rw [halo, two_mul, Real.exp_add, ←sq]
  cases k
  · have t := sq_le_sq₀ (add_nonneg (soft_nonneg q x) zero_le_one) (Real.exp_pos _).le
      |>.mpr (Real.add_one_le_exp _)
    rwa [soft_flat, sub_add_cancel, Real.sq_sqrt (by positivity), ← soft_flat] at t
  · rw [soft_hyp,Real.exp_log (Real.cosh_pos _)]
    linarith [Real.cosh_sq_sub_sinh_sq (dist q x), pow_le_pow_left₀ dist_nonneg
      (Real.self_le_sinh_iff.mpr (dist_nonneg (x := q) (y := x))) 2]

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
