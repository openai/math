module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Running
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Thread
import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Lag

/-! Fit a marker arbitrarily closely at **specified point**. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

variable {D : Venue L}

open Filter _root_.Topology

lemma Live.pins [Grid L] [Wind L] [SlopeTensor B.R] [TotalOnKit B.R]
    (P : D.Live) : D.Pins := by
  intro x a d ε ha had hε
  obtain ⟨u,hu,hε'⟩ := exists_between (show a < a + ε by linarith)
  obtain ⟨s,hs,hsu⟩ := exists_between hu
  obtain ⟨t,ht⟩ := exists_gt (max s d)
  have one : ∀ᶠ z : L.Z in 𝓝 1,
      a < z.scale * s ∧ d < z.scale * t ∧ z.scale * u < a + ε := by
    have k (r : ℝ) : Tendsto (fun z : L.Z => z.scale * r) (𝓝 1) (𝓝 r) := by
      simpa using (TimeGroup.continuous_scale.tendsto (1 : L.Z)).mul_const r
    exact ((k s).eventually (lt_mem_nhds hs)).and
      (((k t).eventually (lt_mem_nhds ((le_max_right ..).trans_lt ht))).and
        ((k u).eventually (gt_mem_nhds hε')))
  have c := P.chosen x
  obtain ⟨f,hf,y,⟨z,link,las,ldt,lu⟩,_,ty⟩ := P.good c
    (meet_link (D.eye x) _ 1 (one_smul ..) (P.cont c) one)
    (ha.trans hs) ((le_max_left ..).trans ht.le) hsu
  rw [P.sample] at link
  obtain ⟨g,hg⟩ := (fare_gust z).sends f
  refine ⟨g, (D.thread_le g x ha.le).antisymm ?_, (D.thread_mono g x ldt.le).trans ?_⟩
  · have m : z.scale * s ≤ D.thread g x (z.scale * s) := by
      rw [P.scale_thread x hg,link,thread,P.read c]
      exact mul_le_mul_of_nonneg_left ((le_div_iff₀' f.pos).mpr (hf.deep c (Subset.refl _) y))
        z.scale_pos.le
    linarith [D.thread_lip g x ha.le las.le]
  · rw [P.scale_thread x hg,link,thread,P.read c]
    exact (mul_le_mul_of_nonneg_left ((div_le_iff₀' f.pos).mpr ty.le)
      z.scale_pos.le).trans lu.le

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
