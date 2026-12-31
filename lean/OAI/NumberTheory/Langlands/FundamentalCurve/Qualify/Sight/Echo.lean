module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.SensorCross
import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.Analysis

/-!
# Peak control from fixed-depth seed lengths
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Sight

open ArithmeticIntersections Arith Filter Set TimeGroup
open scoped Ac

variable {G : Type} [Group G]
variable {R : Arith} [R.NeutralTensor]
variable {D : R.wires.SubRightAct (TimeGroup G)}
variable {C W : R.N}
variable [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {P : PrimePlaces R}
variable (v : Sight P D) [GermSpecAPI]

open JetLaw

omit [MeasurableSpace G] [BorelSpace G] [CompactSpace G] in
theorem echo_cont (s : ProbeSeed D C) {d : TimeGroup G → ℝ}
    (hd : Continuous d) (hn : ∀ z, 0 ≤ d z) :
    Continuous (fun z => v.echoLen z s (d z)) := by
  let p : Bool → TimeGroup G → Probe (R.ofN C)
    | false, _ => .cut (fun _ => s.X)
    | true, z => .cut (v.drive z s)
  have hp (i) : Probe.ContinuousFamily (p i) := by
    cases i
    · exact .cuts fun _ => Metric.equicontinuousAt_iff_right.mpr fun _ he =>
        Eventually.of_forall fun _ _ => by simpa using he
    · refine .cuts ?_
      have hc : Continuous (fun z => turn D C (z * v.θ⁻¹) s.Y) :=
        (continuous_turn v.continuous).comp (continuous_id.mul continuous_const)
      refine fun z => Metric.equicontinuousAt_iff_right.mpr fun ε he => ?_
      filter_upwards [hc.continuousAt (Metric.ball_mem_nhds _ he)] with u hu
      intro n
      unfold drive
      rw [s.jet.inv_dist, dist_comm]
      exact hu
  have h := (v.control _).continuous_colen hn hd (.inf (.leaf false) (.leaf true)) hp
  refine ((hd.mul (continuous_const (y := (R.ofN C).rank))).sub h).congr fun z => ?_
  dsimp only [Pi.sub_apply, Pi.mul_apply]
  unfold colen gap
  rw [top_inf_eq, v.γ.rk_top, max_eq_left (hn z), sub_sub_cancel]
  rfl

variable [TangentAPI]

theorem curve_cont (s : ProbeSeed D C) {d : TimeGroup G → ℝ}
    (hd : Continuous d) (hn : ∀ z, 0 < d z) {x : ℝ} (hx : x ∈ Icc 0 1) :
    Continuous (fun z => v.curves (d z) z s.expr [] x) := by
  simp_rw [v.probe_curve _ _ (hn _) hx]
  exact (v.echo_cont _ (continuous_const.mul hd)
    (fun _ => mul_nonneg hx.1 (hn _).le)).div hd (fun _ => (hn _).ne')

variable [SlopeTensor R] (z : TimeGroup G) (s : ProbeSeed D C)
variable (hc : (R.ofN C).rank = 1) {d : ℝ} (hd : 0 < d)

include hd hc
open Polarize

theorem low {a : ℝ}
    (h : ∀ t, 0 < t → t ≤ d → v.echoLen z s t ≤ a * t) :
    Peak (v.curves d z s.expr []) a 0 := by
  refine ⟨left_mem_Icc.mpr zero_le_one, fun {x} hx => ?_⟩
  rcases hx.1.eq_or_lt with h0|hp
  · subst x; exact le_rfl
  rw [(v.curve_law z hc hd s.expr).zero [], mul_zero, sub_zero, sub_nonpos,
    v.probe_curve z s hd hx, div_le_iff₀ hd, mul_assoc]
  exact h _ (mul_pos hp hd) (mul_le_of_le_one_left hd.le hx.2)

/-- A lower slope on the next length-interval implies a high peak. -/
theorem high {a : ℝ}
    (h : a * d ≤ v.echoLen z s (2*d) - v.echoLen z s d) :
    Peak (v.curves d z s.expr []) a 1 := by
  have hd' : 0 < 2*d := by positivity
  have hs := (v.curve_law z hc hd' s.expr).slopes []
  refine peak_one_of_double hs ?_ ?_
  · intro x hx
    rw [v.probe_curve z s hd hx,
      v.probe_curve z s hd' (show x/2 ∈ Icc 0 1 from
        ⟨by linarith [hx.1], by linarith [hx.2]⟩), show x/2*(2*d)=x*d by ring]
    ring
  · rw [v.probe_curve z s hd' (right_mem_Icc.mpr zero_le_one),
      v.probe_curve z s hd' (show (1:ℝ)/2 ∈ Icc 0 1 by constructor <;> norm_num),
      one_mul, show 1/2*(2*d)=d by ring]
    rw [← sub_div]
    calc
      a ≤ (v.echoLen z s (2*d) - v.echoLen z s d)/d := (le_div_iff₀ hd).mpr h
      _ = _ := by ring

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Sight
