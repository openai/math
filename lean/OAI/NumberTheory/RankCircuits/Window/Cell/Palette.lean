module

public import OAI.NumberTheory.RankCircuits.Window.Integral
public import OAI.NumberTheory.RankCircuits.Window.Kernel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Function.Floor

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open scoped Topology


abbrev Style := ℝ × ℝ

/-- A palette of clip radii: an intended number of subtiles in each
cell (giving a phase period), and bounded positive radii with a sampling law. -/
structure Palette where
  n : ℕ
  np : 0 < n
  c : ℝ → ℝ
  meas : Measurable c
  cap : ℝ
  mem : ∀ x, c x ∈ Set.Ioc 0 cap
  base : Measure ℝ
  prob : IsProbabilityMeasure base

attribute [fun_prop] Palette.meas
attribute [instance] Palette.prob

namespace Palette

open Set
variable (P : Palette)

lemma cap_pos : 0 < P.cap := (P.mem 0).1.trans_le (P.mem 0).2

def period := width / (P.n : ℝ)

lemma n_real : 1 ≤ (P.n : ℝ) := by exact_mod_cast P.np

lemma period_pos : 0 < P.period := div_pos width_pos (by exact_mod_cast P.np)

lemma period_le : P.period ≤ width := div_le_self width_pos.le P.n_real

def wrap := toIocMod P.period_pos 0

lemma wrap_mem (x : ℝ) : P.wrap x ∈ Ioc 0 P.period := by
  simpa [wrap] using toIocMod_mem_Ioc P.period_pos 0 x

lemma wrap_self {x : ℝ} (h : x ∈ Ioc 0 P.period) : P.wrap x = x :=
  (toIocMod_eq_self _).mpr (by simpa)

lemma wrap_wrap (x : ℝ) : P.wrap (P.wrap x) = P.wrap x := P.wrap_self (P.wrap_mem x)

@[fun_prop] lemma measurable_wrap : Measurable P.wrap := by
  unfold wrap
  simp_rw [show toIocMod P.period_pos 0 = (fun x => _) from
    funext (toIocMod_eq_sub_fract_mul P.period_pos 0)]
  fun_prop

def unif : Measure ℝ :=
  (ENNReal.ofReal P.period)⁻¹ • volume.restrict (Ioc 0 P.period)

instance : IsProbabilityMeasure P.unif := by
  constructor
  simp [unif]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr P.period_pos).ne'
    ENNReal.ofReal_ne_top

lemma int_unif (f : ℝ → ℝ) :
    ∫ x, f x ∂P.unif = P.period⁻¹ * ∫ x in (0:ℝ)..P.period, f x := by
  rw [unif, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal P.period_pos.le, smul_eq_mul,
    intervalIntegral.integral_of_le P.period_pos.le]

lemma int_rotate (t : ℝ) (f : ℝ → ℝ) :
    ∫ x, f (P.wrap (t+x)) ∂P.unif = ∫ x, f x ∂P.unif := by
  have hp : Function.Periodic (fun x => f (P.wrap x)) P.period :=
    fun x => congrArg f (toIocMod_periodic P.period_pos 0 x)
  rw [int_unif, int_unif, intervalIntegral.integral_comp_add_left (fun x => f (P.wrap x)),
    add_zero, hp.intervalIntegral_add_eq _ 0, zero_add,
    intervalIntegral.integral_of_le P.period_pos.le,
    intervalIntegral.integral_of_le P.period_pos.le]
  exact congrArg (_ * ·) (setIntegral_congr_fun measurableSet_Ioc
    (fun _ hx => congrArg f (P.wrap_self hx)))

def law : Measure Style := P.unif.prod P.base

instance : IsProbabilityMeasure P.law := by unfold law; infer_instance

/-- The style at relative coordinate t. -/
def atStyle (t : ℝ) (a : Style) : Style := (P.wrap (t+a.1),a.2)

@[fun_prop] lemma meas_atStyle : Measurable (Function.uncurry P.atStyle) := by
  unfold Function.uncurry atStyle; fun_prop

lemma at_mp (t : ℝ) : MeasurePreserving (P.atStyle t) P.law P.law := by
  suffices h : MeasurePreserving (fun x => P.wrap (t+x)) P.unif P.unif from
    h.prod (MeasurePreserving.id _)
  have hm : Measurable (fun x => P.wrap (t+x)) := by fun_prop
  refine ⟨hm, ?_⟩
  ext s hs
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [← measureReal_def, ← measureReal_def, ← integral_indicator_one hs,
    ← integral_indicator_one hs, integral_map hm.aemeasurable, int_rotate]
  exact aestronglyMeasurable_const.indicator hs

def z (x : ℝ) : ℝ := exp (P.wrap x / 2)
def C (a : Style) : ℝ := P.z a.1 * P.c a.2
def norm : ℝ := ∫ x, exp (-P.wrap x) ∂P.unif
def f (x : ℝ) : ℝ := exp (-P.wrap x) / P.norm

@[fun_prop] lemma meas_z : Measurable P.z := by unfold z; fun_prop
@[fun_prop] lemma meas_C : Measurable P.C := by unfold C; fun_prop
@[fun_prop] lemma meas_f : Measurable P.f := by unfold f; fun_prop

lemma z_lower (x : ℝ) : 1 ≤ P.z x := one_le_exp (half_pos (P.wrap_mem x).1).le

lemma z_upper (x : ℝ) : P.z x ≤ 1 + P.period := by
  unfold z
  apply le_trans (b := exp (P.period / 2))
  · gcongr; exact (P.wrap_mem x).2
  have hp := P.period_pos
  have hu := P.period_le.trans_lt width_lt_half
  apply (exp_bound_div_one_sub_of_interval (by positivity) (by linarith)).trans
  rw [div_le_iff₀ (by linarith)]
  nlinarith

lemma z_le (x : ℝ) : P.z x ≤ 2 :=
  (P.z_upper _).trans (by linarith [P.period_le, width_lt_half])

lemma C_pos (a : Style) : 0 < P.C a :=
  mul_pos (zero_lt_one.trans_le (P.z_lower _)) (P.mem _).1

lemma C_le (a : Style) : P.C a ≤ 2*P.cap :=
  mul_le_mul (P.z_le _) (P.mem _).2 (P.mem _).1.le (by norm_num)

lemma C_sub (a : Style) : |P.C a - P.c a.2| ≤ P.period * P.cap := by
  rw [C, ← sub_one_mul, abs_mul,
    abs_of_nonneg (sub_nonneg.mpr (P.z_lower _)), abs_of_pos (P.mem _).1]
  exact mul_le_mul (by linarith [P.z_upper a.1]) (P.mem _).2 (P.mem _).1.le P.period_pos.le

lemma expWrap_le (x : ℝ) : exp (-P.wrap x) ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (P.wrap_mem _).1.le)

lemma norm_ge : 1/2 ≤ P.norm := calc
  _ = ∫ _x, (1/2:ℝ) ∂P.unif := by simp
  _ ≤ _ := by
    unfold norm
    refine integral_mono (integrable_const _) (intable_c (by fun_prop) 1
      (fun x => by rw [abs_of_pos (exp_pos _)]; exact P.expWrap_le x)) ?_
    intro x
    linarith [add_one_le_exp (-P.wrap x), (P.wrap_mem x).2, P.period_le, width_lt_half]

lemma norm_pos : 0 < P.norm := (by norm_num : (0:ℝ) < 1/2).trans_le P.norm_ge

lemma f_pos (x : ℝ) : 0 < P.f x := div_pos (exp_pos _) P.norm_pos

lemma f_le (x : ℝ) : P.f x ≤ 2 :=
  (div_le_iff₀ P.norm_pos).mpr (by linarith [P.expWrap_le x, P.norm_ge])

lemma int_f : ∫ x, P.f x ∂P.unif = 1 := by
  unfold f
  rw [integral_div]
  exact div_self P.norm_pos.ne'

lemma intable_f : Integrable P.f P.unif :=
  intable_c (by fun_prop) 2 (fun x => by rw [abs_of_pos (P.f_pos _)]; exact P.f_le x)

lemma law_f : ∫ a, P.f a.1 ∂P.law = 1 :=
  (int_map measurePreserving_fst P.f (by fun_prop)).trans P.int_f

end Palette

end OAI.NumberTheory.RankCircuits.Window
