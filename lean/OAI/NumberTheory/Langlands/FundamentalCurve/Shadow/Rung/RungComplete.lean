module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung.RungHeight
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.WireSys.AttainedSub
import OAI.NumberTheory.Langlands.WireSys.AttainedBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Domain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.MorMetric

/-! # Wire completeness by USC of graph degree -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
variable (L : T.Level) {X Y Z : B.R.NG} {f : Mor X Y}

open Filter _root_.Topology

private theorem sublevel [ResolutionAPI false] (f : Mor X Y) (b : ℝ) :
    (s L).rat f ∧ (s L).height f ≤ b ↔
      (((-b : ℝ) : EReal) ≤
        ((B.R.ofNG X).bip (B.R.ofNG Y)).d (B.R.ng.map f).graph) ∧
        L.D.sub.mem (X := bip X Y) (B.R.ng.map f).graph := by
  rw [charge]
  change L.WireRat f ∧ _ ↔ _
  rw [L.wireRat_iff]
  constructor
  · rintro ⟨⟨rf,m⟩,h⟩
    refine ⟨?_,m⟩
    rw [rf.d_graph]
    exact EReal.coe_le_coe (neg_le.mp h)
  · rintro ⟨g,m⟩
    have rf : (B.R.ofNG X).Rat (B.R.ofNG Y) (B.R.ng.map f) :=
      Bundle.d_ne_bot.mp ((EReal.bot_lt_coe _).trans_le g).ne'
    rw [rf.d_graph,EReal.coe_le_coe_iff] at g
    exact ⟨⟨rf,m⟩,neg_le.mp g⟩

public theorem complete_height [ResolutionAPI false] [B.R.Coherent] [L.D.sub.sys.Attained]
    (b : ℝ) (f : ℕ → Mor X Y) (hb : ∀ n, (s L).rat (f n) ∧ (s L).height (f n) ≤ b)
    (hc : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, (s L).rank (f m - f n) ≤ ε) :
    ∃ g, (s L).rat g ∧ (s L).height g ≤ b ∧
      Tendsto (fun n => (s L).rank (f n - g)) atTop (𝓝 0) := by
  have ic : CauchySeq (fun n => B.R.ng.map (f n)) := by
    refine Metric.cauchySeq_iff.mpr fun ε he => ?_
    obtain ⟨N,hN⟩ := hc _ (half_pos he)
    exact ⟨N, fun i hi j hj => (hN i hi j hj).trans_lt (half_lt_self he)⟩
  obtain ⟨g,hg⟩ := cauchySeq_tendsto_of_complete ic
  have gr := Mor.lipschitzWith_graph.continuous.continuousAt.tendsto.comp hg
  have k := fun n => (sublevel L _ _).mp (hb n)
  obtain ⟨a,c⟩ := (sublevel (X := X) (Y := Y) L g b).mpr
    ⟨((Coherent.usc _).isClosed_preimage _).mem_of_tendsto gr
        (Eventually.of_forall fun n => (k n).1),
     (L.D.sub.attainClosed_of_attained.metricClosed _).mem_of_tendsto gr
        (Eventually.of_forall fun n => (k n).2)⟩
  exact ⟨g,a,c,tendsto_iff_dist_tendsto_zero.mp hg⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung
