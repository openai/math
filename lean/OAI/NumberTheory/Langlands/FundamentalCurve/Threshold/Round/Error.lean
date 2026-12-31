module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Threshold.Round
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Polarization error is the shift of the mean
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Threshold
open MeasureTheory Set Filter _root_.Topology Meter WireSys
open scoped Ac

namespace Round
variable {C : Ac} [Tensor C] {S T : WireSys C} [T.Independent]
  {X Y : C} {G : Type*} [MeasurableSpace G]
  {f : S.Emb T} {u : T.Label X G} (r : Round f u Y)

def mean : ℝ := ∫ g, r.F g ∂u.measure

lemma int_F : Integrable r.F u.measure :=
  Integrable.of_bound r.measurable_F.aestronglyMeasurable 1
    (.of_forall fun g ↦ by rw [Real.norm_of_nonneg (r.bounds g).1]; exact (r.bounds g).2)

lemma mean_bounds : r.mean ∈ Icc 0 (u.measure.real univ) := by
  refine ⟨integral_nonneg (fun g ↦ (r.bounds g).1), ?_⟩
  simpa [mean] using integral_mono r.int_F (integrable_const (1 : ℝ)) (fun g ↦ (r.bounds g).2)

lemma mean_add : r.lo.mean + r.hi.mean = r.mean + r.mean := by
  unfold mean
  rw [← integral_add r.lo.int_F r.hi.int_F, ← integral_add r.int_F r.int_F]
  congr 1
  ext g
  rw [lo_F, hi_F]
  ring

private def loss (p b : ℝ) := if b < p then 1 - p else p

private lemma loss_bounds {p : ℝ} (hp : p ∈ Icc 0 1) (b : ℝ) : loss p b ∈ Icc 0 1 := by
  rcases hp with ⟨_, _⟩
  unfold loss
  split <;> constructor <;> linarith

private lemma integral_loss {p : ℝ} (hp : p ∈ Icc 0 1) :
    ∫ b in Icc (0 : ℝ) 1, loss p b = 2 * (p - p^2) := by
  have h b : loss p b = p + (Iio p).indicator (fun _ => 1 - 2 * p) b := by
    unfold loss
    by_cases hb : b < p <;> simp [hb]
    ring
  simp_rw [h]
  rw [integral_add (integrable_const _) ((integrable_const _).indicator measurableSet_Iio),
    setIntegral_indicator measurableSet_Iio, setIntegral_const, setIntegral_const,
    show Icc 0 1 ∩ Iio p = Ico 0 p by ext; simp; grind]
  simp [hp.1]
  ring

local notation "v" => volume.restrict (Icc (0 : ℝ) 1)

private lemma int_loss :
    Integrable (fun z : ℝ × G ↦ loss (r.F z.2) z.1) ((v).prod u.measure) := by
  have hm : Measurable (fun z : ℝ × G => r.F z.2) := r.measurable_F.comp (measurable_snd (α := ℝ))
  refine Integrable.of_bound (Measurable.ite (measurableSet_lt measurable_fst hm)
    (measurable_const.sub hm) hm).aestronglyMeasurable 1 (.of_forall fun z ↦ ?_)
  have h := loss_bounds (r.bounds z.2) z.1
  exact (Real.norm_of_nonneg h.1).le.trans h.2

variable (hc : f.range.AttainClosed)

def err (b : ℝ) : ℝ := dist (S.ten.cyl Y (r.cell hc b)) r.cut / S.mass Y

private lemma err_eq : r.err hc = fun b => ∫ g, loss (r.F g) b ∂u.measure := by
  ext b
  unfold err
  rw [← f.dist_app, f.app_cyl, r.recover_cell, dist_eq_rdist,
    (r.plate Y b).rdist_eq r.tag, ← integral_div]
  congr 1
  ext g
  have h0 : rk (⊥ : T.pred Y) = 0 := T.len.bot
  unfold loss
  split <;> simp [F, rdist, gap, h0, sub_div, ← f.mass_eq, r.pos.ne']

lemma int_err : Integrable (r.err hc) v := (r.err_eq hc) ▸ r.int_loss.integral_prod_left

lemma integral_err : ∫ b, r.err hc b ∂v = 2 * (r.mean - r.lo.mean) := by
  rw [r.err_eq, integral_integral_swap r.int_loss]
  unfold mean
  rw [← integral_sub r.int_F r.lo.int_F, ← integral_const_mul]
  congr 1
  ext g
  rw [integral_loss (r.bounds g), lo_F]

end Round

end OAI.NumberTheory.Langlands.FundamentalCurve.Threshold
