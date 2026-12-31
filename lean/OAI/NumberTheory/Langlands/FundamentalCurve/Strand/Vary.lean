module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Stands
public import OAI.NumberTheory.Langlands.TraceProbe
public import OAI.NumberTheory.Langlands.FundamentalCurve.Area.Backdrop

/-! Lag persists for nearby translations of the object. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand
open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

open Area Filter
open scoped Topology
variable [Wind L] [SlopeTensor B.R]

def curtain (L : T.Level) : Backdrop L.H B.R :=
  Backdrop.ofTMap (realizer L).toTMap (realizer L).toMap.rank_eq

def blown (z : L.Z) : Backdrop L.H B.R :=
  Backdrop.ofTMap ((gust z).toTMap.seq (realizer L).toTMap)
    (fun _ => ((realizer L).toMap.rank_eq _).trans (rank_gust ..))

variable [HaveSpectrum] [B.Valid] [T.Valid] {v : B.R.Place} (e : v.Eval) (X : L.H.C)

lemma gust_cont (s : ℝ) :
    Continuous fun z => e.trace ((realizer L).c ((gust z).c X)) s := by
  rcases le_or_gt s 0 with h|h
  · simp only [e.trace_of_nonpos _ h]
    exact continuous_const
  have p := traceProbe e (realizer L).toMap h
  rw [continuous_iff_continuousAt]
  intro z
  refine Metric.tendsto_nhds.mpr ?_
  intro ε pos
  have t : Tendsto (z⁻¹ * ·) (𝓝 z) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := z⁻¹)).mul (continuous_id.tendsto z)
  filter_upwards [t.eventually
    (L.structured.small ((gust z).c X) (ε/s) (div_pos pos h))] with w hw
  obtain ⟨i⟩ := gust_pair z (z⁻¹*w) X
  rw [mul_inv_cancel_left] at i
  rw [Real.dist_eq, ← e.trace_iso ((realizer L).c.iso i)]
  apply (div_lt_div_iff_of_pos_right h).mp
  specialize hw _ p
  rw [← sub_div, abs_div, abs_of_pos h] at hw
  exact hw

lemma gust_easy (z : L.Z) {s t r : ℝ} (hs : 0 ≤ s) (ht : s < t)
    (h : e.slope ((realizer L).c ((gust z).c X)) (z.scale * s) < r) :
    ∀ᶠ w in 𝓝 z, e.slope ((realizer L).c ((gust w).c X)) (w.scale * t) < r := by
  let a := z.scale * s
  have ha : 0 ≤ a := mul_nonneg z.scale_pos.le hs
  obtain ⟨b,ab,bt⟩ := exists_between ((mul_lt_mul_of_pos_left ht z.scale_pos) : a < _)
  have l := ((e.trace_sub_bounds _ ha ab.le).2.trans_lt
    (mul_lt_mul_of_pos_right h (sub_pos.mpr ab)))
  filter_upwards [
    ((gust_cont e X b).sub (gust_cont e X a)).continuousAt.eventually
      (gt_mem_nhds l), (TimeGroup.continuous_scale.mul continuous_const).continuousAt.eventually
        (lt_mem_nhds bt)] with w lw bw
  refine (e.slope_anti _ bw.le).trans_lt ?_
  exact (mul_lt_mul_iff_left₀ (sub_pos.mpr ab)).mp
    ((e.trace_sub_bounds _ ha ab.le).1.trans_lt lw)
end OAI.NumberTheory.Langlands.FundamentalCurve.Strand
