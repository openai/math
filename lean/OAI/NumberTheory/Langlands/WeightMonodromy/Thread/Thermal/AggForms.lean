module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal.Loeb
public import OAI.NumberTheory.Langlands.LMS.AggregateAPI
import OAI.NumberTheory.Langlands.BTMetric
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Aggregating recovered scenarios -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal

open Bose Tensor Filter Topology Matrix Kronecker Classical
open scoped Ac

variable {K : Type} [Field K] {T : Thermal K} {A B D E : Row Wires}

open MeasureTheory
variable [SheetAPI] [ForkAPI] [ClearAPI] [RecoveryAPI.{0}]

def localSys (a : T.Scenario) : LMS Wires := a.recovers.S
def localPt (x : T.charts A) (a : T.Scenario) : localSys a A := a.recovers.map x

def Dsq (x y : T.charts A) (a : T.Scenario) := dist (localPt x a) (localPt y a) ^ 2
def Dm (x y : T.charts A) (a : T.Scenario) := rk (localPt x a) - rk (localPt y a)
def rem (x y : T.charts A) (J : ℝ) (a : T.Scenario) :=
  J ^ 2 * (spot x y J a - 1 - Dm x y a / J)
def cap (x y : T.charts A) (a : T.Scenario) :=
  100 * (1 + spot x y 1 a + spot y x 1 a)

variable (x y : T.charts A) (a : T.Scenario)

lemma local_lower {J : ℝ} (hJ : 0 < J) :
    Real.exp (Dm x y a / J) ≤ spot x y J a :=
  a.recovers.lower x y hJ

lemma rem_upper {J : ℝ} (hJ : 2 ≤ J) : rem x y J a ≤ cap x y a :=
  a.recovers.upper x y hJ

lemma tends_rem : Tendsto (fun J => rem x y J a) atTop (𝓝 (Dsq x y a / 2)) :=
  a.recovers.expansion x y

lemma rem_nonneg {J : ℝ} (hJ : 0 < J) : 0 ≤ rem x y J a := by
  refine mul_nonneg (sq_nonneg _) ?_
  have h := (Real.add_one_le_exp _).trans (local_lower x y a hJ)
  linarith

lemma Dsq_le : ‖Dsq x y a‖ ≤ 2 * cap x y a := by
  have h := le_of_tendsto (tends_rem x y a)
    ((eventually_ge_atTop (2:ℝ)).mono fun _ => rem_upper x y a)
  rw [Real.norm_of_nonneg (show 0 ≤ Dsq x y a from sq_nonneg _)]
  linarith

lemma int_cap : Integrable (cap x y) T.samples :=
  (((integrable_const (1 : ℝ)).add (int_spot x y zero_lt_one)).add
    (int_spot y x zero_lt_one)).const_mul 100

lemma tends_sym :
    Tendsto (fun J => J^2 * (spot x y J a + spot y x J a - 2)) atTop (𝓝 (Dsq x y a)) := by
  have t := (tends_rem x y a).add (tends_rem y x a)
  have e : Dsq y x a = Dsq x y a := by rw [Dsq,Dsq,dist_comm]
  rw [e,add_halves] at t
  apply t.congr
  intro
  unfold rem Dm
  ring

lemma measurable_Dsq : Measurable (Dsq x y) := by
  let J (n : ℕ) : ℝ := n+1
  have t : Tendsto J atTop atTop := tendsto_atTop_mono (fun _ => le_add_of_nonneg_right
    zero_le_one) tendsto_natCast_atTop_atTop
  have u : Tendsto (fun n a => (J n)^2 * (spot x y (J n) a + spot y x (J n) a - 2))
      atTop (𝓝 (Dsq x y)) :=
    tendsto_pi_nhds.mpr fun a => (tends_sym x y a).comp t
  refine measurable_of_tendsto_metrizable (fun n => ?_) u
  have h : 0 < J n := by dsimp [J]; positivity
  exact measurable_const.mul (((spot_obs x y h).measurable.add
    (spot_obs y x h).measurable).sub measurable_const)

lemma int_Dsq : Integrable (Dsq x y) T.samples :=
  ((int_cap x y).const_mul 2).mono' (measurable_Dsq x y).aestronglyMeasurable
    (Eventually.of_forall (Dsq_le x y))

omit [SheetAPI] [ForkAPI] [ClearAPI] [RecoveryAPI] in
lemma rank_dist {S : LMS Wires} (x y : S A) :
    rk x - rk y = (dist (shift x 1) y ^ 2 - dist x y ^ 2 - 1)/2 := by
  rw [BTMetric.dist_shift_left_sq,S.mass]
  ring

lemma dm_eq :
    Dm x y a = (Dsq (T.charts.shift x 1) y a - Dsq x y a - 1)/2 := by
  have e : localPt (T.charts.shift x 1) a = shift (localPt x a) 1 := a.recovers.map_shift x 1
  rw [Dm,rank_dist,Dsq,Dsq,e]

lemma int_dm : Integrable (Dm x y) T.samples := by
  rw [funext (dm_eq x y)]
  exact (((int_Dsq (T.charts.shift x 1) y).sub (int_Dsq x y)).sub (integrable_const _)).div_const _

def avg (x y : T.charts A) := ∫ a, Dm x y a ∂T.samples

lemma int_rem {J : ℝ} (hJ : 0 < J) : Integrable (rem x y J) T.samples :=
  (((int_spot x y hJ).sub (integrable_const _)).sub ((int_dm x y).div_const J)).const_mul _

lemma integral_rem {J : ℝ} (hJ : 0 < J) :
    ∫ a, rem x y J a ∂T.samples = J^2 * (T.Q x.1 y.1 J - 1 - avg x y / J) := by
  unfold rem avg
  rw [integral_const_mul,
    integral_sub (f := fun a => spot x y J a - 1) ((int_spot x y hJ).sub (integrable_const _)) ((int_dm x y).div_const J),
    integral_sub (int_spot x y hJ) (integrable_const _),
    integral_spot _ _ hJ,integral_div,integral_const]
  simp

lemma agg_upper {J : ℝ} (hJ : 2 ≤ J) :
    J^2 * (T.Q x.1 y.1 J - 1 - avg x y / J) ≤
      100 * (1 + T.Q x.1 y.1 1 + T.Q y.1 x.1 1) := by
  have h : 0 < J := lt_of_lt_of_le (by norm_num) hJ
  rw [←integral_rem _ _ h]
  refine (integral_mono (int_rem x y h) (int_cap x y) (fun a => rem_upper x y a hJ)).trans_eq ?_
  unfold cap
  rw [integral_const_mul,integral_add (f := fun a => 1 + spot x y 1 a)
      ((integrable_const _).add (int_spot x y zero_lt_one))
      (int_spot y x zero_lt_one),
    integral_add (integrable_const _) (int_spot x y zero_lt_one),integral_const,
    integral_spot _ _ zero_lt_one,integral_spot _ _ zero_lt_one]
  simp

lemma agg_expansion :
    Tendsto (fun J => J^2 * (T.Q x.1 y.1 J - 1 - avg x y / J)) atTop
      (𝓝 ((∫ a, Dsq x y a ∂T.samples)/2)) := by
  rw [← integral_div]
  refine (tendsto_integral_filter_of_dominated_convergence (F := rem x y) (cap x y)
    ((eventually_gt_atTop (0:ℝ)).mono fun _ h => (int_rem x y h).aestronglyMeasurable)
    ?_ (int_cap x y) (Eventually.of_forall (tends_rem x y))).congr'
    ((eventually_gt_atTop 0).mono fun _ h => integral_rem x y h)
  filter_upwards [eventually_ge_atTop 2,eventually_gt_atTop 0] with J h k
  filter_upwards with a
  rw [Real.norm_of_nonneg (rem_nonneg x y a k)]
  exact rem_upper x y a h

lemma agg_lower {J : ℝ} (hJ : 0 < J) : Real.exp (avg x y / J) ≤ T.Q x.1 y.1 J := by
  let m := avg x y / J
  let f a := Dm x y a / J + (1-m)
  have h (a : T.Scenario) : Real.exp m * f a ≤ spot x y J a := by
    refine le_trans ?_ (local_lower x y a hJ)
    rw [show f a = Dm x y a / J - m + 1 by unfold f;ring]
    exact (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos m).le).trans_eq
      (by rw [←Real.exp_add]; congr 1; ring)
  have hy := (int_dm x y).div_const J
  have hf : Integrable f T.samples := hy.add (integrable_const _)
  rw [←integral_spot _ _ hJ]
  refine Eq.trans_le ?_ (integral_mono (hf.const_mul _) (int_spot x y hJ) h)
  unfold f
  rw [integral_const_mul,integral_add hy (integrable_const _),integral_div,integral_const]
  simp [m,avg]

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal
