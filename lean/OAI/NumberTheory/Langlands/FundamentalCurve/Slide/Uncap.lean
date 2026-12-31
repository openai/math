module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Slide.Game
public import OAI.NumberTheory.Langlands.Degree.EnergyProfit

/-!
# Books and energy budgets for degrees
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Slide

open Filter Topology MeasureTheory Set

namespace Uncap

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] (D : Degree L)

def book : Book where
  c := D.profit
  p t := D.profit t + t * rk (⊤ : L) - D.total
  cpos := D.profit_nonneg
  ppos t := by linarith only [D.total_sub_le_profit t]
  cmono := D.profit_antitone
  pmono := by
    intro s t h
    dsimp
    linarith only [D.profit_sub_le h]
  cc := D.profit_continuous
  pc := (D.profit_continuous.add (continuous_id.mul continuous_const)).sub continuous_const

lemma parity (t) : (book D).c t - (book D).p t = D.total - rk (⊤ : L) * t := by
  dsimp [book]; ring

lemma tails : Tendsto ((book D).tail 0) atTop (𝓝 0) := by
  have h := D.tendsto_profit_atTop.add
    ((D.tendsto_profit_atBot.comp tendsto_neg_atTop_atBot).sub_const D.total)
  change Tendsto (fun t => (book D).tail 0 t) _ _
  simpa [Book.tail, book, Function.comp_def] using h

lemma lim :
    Tendsto (fun R => 2 * ENNReal.ofReal ((book D).half 0 R)) atTop (𝓝 D.energy) := by
  have e : (fun t => D.profit t + D.loss t) = (book D).tail 0 := by
    ext; simp [Degree.loss, Book.tail, book]; ring
  rw [D.energy_integral]
  simp_rw [congrFun e]
  apply ENNReal.Tendsto.const_mul _ (by simp)
  have h := tendsto_measure_iUnion_atTop
    (μ := volume.withDensity (fun t => ENNReal.ofReal ((book D).tail 0 t)))
    (show Monotone (Ioc (0:ℝ)) from fun _ _ h => Ioc_subset_Ioc_right h)
  have u : (⋃ t : ℝ, Ioc 0 t) = Ioi 0 :=
    iUnion_Ioc_eq_Ioi_self_iff.mpr fun x _ => ⟨x,le_rfl⟩
  rw [u, withDensity_apply _ measurableSet_Ioi, restrict_Ioi_eq_restrict_Ici] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  have c := (book D).tail_cont 0
  rw [Function.comp_apply, withDensity_apply _ measurableSet_Ioc, Book.half, intg_eq c,
    intervalIntegral.integral_of_le hR]
  exact (ofReal_integral_eq_lintegral_ofReal c.integrableOn_Ioc
    (Eventually.of_forall ((book D).tail_pos _))).symm

lemma finite (B : ℝ) (h : ∀ R, 0 < R → (book D).half 0 R ≤ B) : D.energy ≠ ⊤ := by
  refine ne_top_of_le_ne_top (show (2 * ENNReal.ofReal B) ≠ ⊤ by finiteness)
    (le_of_tendsto (lim D) ?_)
  filter_upwards [eventually_gt_atTop 0] with R hR
  exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (h R hR))

lemma lim_real (h : D.energy ≠ ⊤) :
    Tendsto ((book D).half 0) atTop (𝓝 (D.energy.toReal / 2)) := by
  refine (((ENNReal.tendsto_toReal h).comp (lim D)).div_const 2).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  rw [Function.comp_apply, ENNReal.toReal_mul, ENNReal.toReal_ofReal ((book D).half_pos _ hR)]
  norm_num

/-- Half centered moment (for finite energy). -/
def cap (g : ℝ) := (D.energy.toReal - 2*g*D.total + rk (⊤ : L)*g^2)/2

lemma le_cap (h : D.energy ≠ ⊤) (g R) : (book D).half g R ≤ cap D g := by
  have ht := D.energy_add_flat (-g) (D.energy_ne_top.mp h)
  have e : (book D).tail g = (book (D + Degree.flat (-g))).tail 0 := by
    ext t
    simp [book, Book.tail, Degree.total_flat, add_comm t g, show -t + g = g-t by ring]
    ring
  unfold cap
  rw [Book.half,e, show D.energy.toReal - 2*g*D.total + rk (⊤ : L)*g^2 =
      (D + Degree.flat (-g)).energy.toReal by rw [ht.2]; ring]
  refine ge_of_tendsto (lim_real _ ((Degree.energy_ne_top _).mpr ht.1)) ?_
  filter_upwards [eventually_ge_atTop R] with t h
  exact Book.half_mono _ _ h
