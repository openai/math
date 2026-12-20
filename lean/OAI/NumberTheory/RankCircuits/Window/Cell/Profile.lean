module

public import OAI.NumberTheory.RankCircuits.Window.Cell.Tests
public import OAI.NumberTheory.RankCircuits.Window.Heat.Mixed

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open scoped Topology


lemma bank_nonneg (X : ℝ) : 0 ≤ bank X := by unfold bank; positivity

lemma jitter_pos (X : ℝ) : 0 < jitter X := by unfold jitter; positivity

lemma jitWeight_nonneg (X : ℝ) : 0 ≤ jitWeight X := by unfold jitWeight; positivity

namespace Palette

variable (P : Palette) (X : ℝ)

abbrev two := P.law.prod P.law

lemma swap : MeasurePreserving Prod.swap P.two P.two := ⟨by fun_prop, Measure.prod_swap⟩

@[fun_prop] lemma meas_b : Measurable (P.b X) := by unfold b; fun_prop
@[fun_prop] lemma meas_fb : Measurable (P.fb X) := by unfold fb; fun_prop
@[fun_prop] lemma meas_ff : Measurable P.ff := by unfold ff; fun_prop

lemma ff_pos (a : Two) : 0 < P.ff a := mul_pos (P.f_pos _) (P.f_pos _)
lemma ff_int : Integrable P.ff P.two :=
  let i : Integrable (fun a : Style => P.f a.1) P.law :=
    measurePreserving_fst.integrable_comp_of_integrable P.intable_f
  i.mul_prod i

lemma ff_le (a : Two) : P.ff a ≤ 2*2 :=
  mul_le_mul (P.f_le _) (P.f_le _) (P.f_pos _).le (by norm_num)

lemma int_ff : ∫ a, P.ff a ∂P.two = 1 := by
  unfold ff
  rw [integral_prod_mul (fun a : Style => P.f a.1) (fun a : Style => P.f a.1),
    law_f, one_mul]

lemma abs_weighted {F : Two → ℝ} {B : ℝ} (h : ∀ a, |F a| ≤ B) :
    |∫ a, P.ff a * F a ∂P.two| ≤ B := by
  apply abs_int_bound (fun a => P.ff a * B) (P.ff_int.mul_const B)
  · intro a
    rw [abs_mul, abs_of_pos (P.ff_pos _)]
    exact mul_le_mul_of_nonneg_left (h a) (P.ff_pos _).le
  · rw [integral_mul_const, int_ff, one_mul]

lemma intable_weighted {F : Two → ℝ} (hm : Measurable F) {B : ℝ} (h : ∀ a, |F a| ≤ B) :
    Integrable (fun a => P.ff a * F a) P.two := by
  apply intable_of_bound _ (P.ff_int.mul_const B)
    (P.meas_ff.mul hm).aestronglyMeasurable
  intro a
  rw [Pi.mul_apply, abs_mul, abs_of_pos (P.ff_pos _)]
  exact mul_le_mul_of_nonneg_left (h _) (P.ff_pos _).le

lemma b_nonneg (a : Style) : 0 ≤ P.b X a :=
  mul_nonneg (bank_nonneg _) (zero_le_one.trans (P.z_lower _))

lemma abs_b (a : Style) : |P.b X a| ≤ bank X * 2 := by
  rw [abs_of_nonneg (P.b_nonneg _ _)]
  exact mul_le_mul_of_nonneg_left (P.z_le _) (bank_nonneg _)

lemma abs_fb (a : Style) : |P.fb X a| ≤ 2 * (bank X * 2) := by
  rw [fb, abs_mul, abs_of_pos (P.f_pos _)]
  exact mul_le_mul (P.f_le _) (P.abs_b _ _) (abs_nonneg _) (by norm_num)

lemma fb_int : Integrable (P.fb X) P.law :=
  intable_c (P.meas_fb X).aestronglyMeasurable _ (P.abs_fb X)

def bankAvg := ∫ a, P.fb X a ∂P.law
def zCoeff := P.bankAvg X ^ 2

lemma zCoeff_le : |P.zCoeff X| ≤ (2 * (bank X * 2))^2 := by
  rw [zCoeff, abs_pow]
  gcongr
  exact abs_int_le (P.abs_fb X)

def covAvg (φ t : ℝ) :=
  ∫ a, P.ff a * clipCov φ (P.C a.1 / t) (P.C a.2 / t) ∂P.two

lemma intable_cov (φ t : ℝ) :
    Integrable (fun a => P.ff a * clipCov φ (P.C a.1 / t) (P.C a.2 / t)) P.two :=
  P.intable_weighted (by fun_prop) (fun _ => clipCov_le ..)

lemma covAvg_le (φ t : ℝ) : |P.covAvg φ t| ≤ 2 :=
  P.abs_weighted (fun _ => clipCov_le ..)

variable (S : Set Nat.Primes) (θ : Nat.Primes → ℝ)

def mixedAvg (t d : ℝ) :=
  kernel S (fun q => P.covAvg (ppAngle θ q) t) d

lemma cont_mixedAvg (t : ℝ) : Continuous (P.mixedAvg S θ t) := continuous_kernel ..

lemma mixedAvg_le (t d : ℝ) : |P.mixedAvg S θ t d| ≤ mass S d * 2 :=
  kernel_bound S (fun _ => P.covAvg_le ..)

lemma mixedAvg_lip (t : ℝ) {d d' : ℝ} (hd : |d-d'| ≤ 1/2) :
    |P.mixedAvg S θ t d - P.mixedAvg S θ t d'| ≤ mass S d' * (|d-d'| * 2) :=
  kernel_lip S (fun _ => P.covAvg_le ..) hd

lemma mixedAvg_int (t d : ℝ) :
    P.mixedAvg S θ t d =
      ∫ a, P.ff a * mixed S θ d (P.C a.1 / t) (P.C a.2 / t) ∂P.two := by
  rw [mixedAvg]
  unfold covAvg
  rw [← int_kernel S (f := fun a q => P.ff a *
    clipCov (ppAngle θ q) (P.C a.1 / t) (P.C a.2 / t)) (fun q => P.intable_cov _ _)]
  apply integral_congr_ae
  exact .of_forall fun a => by
    dsimp only
    rw [mul_comm (P.ff a) (mixed ..), mixed, kernel_mul]
    simp_rw [mul_comm (P.ff a)]

lemma mixedAvg_bound (t : ℝ) {d B : ℝ} (h : MixedBound S θ d B) :
    |P.mixedAvg S θ t d| ≤ B := by
  rw [mixedAvg_int]
  exact P.abs_weighted fun _ => h.2 ..

def scalar (d : ℝ) :=
  P.zCoeff X * Z S d + jitWeight X * P.mixedAvg S θ (jitter X) d

def angular (χ : Color) (d : ℝ) :=
  P.mixedAvg S (colored θ χ) 1 d

def cellAvg (χ : Color) (i d : ℝ) :=
  P.scalar X S θ d + i * P.angular S θ χ d

def echoAvg (χ : Color) (ζ g i d : ℝ) :=
  P.cellAvg X S θ χ i d + exp (-g/2) * (
    P.cellAvg X S θ χ (ζ*i) (g+d) +
    P.cellAvg X S θ χ (ζ*i) (g-d))

end Palette

end OAI.NumberTheory.RankCircuits.Window
