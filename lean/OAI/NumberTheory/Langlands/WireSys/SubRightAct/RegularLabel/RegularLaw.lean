module

public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.RegularLabel
public import OAI.MeasureTheory.Langlands.HaarProb
import OAI.NumberTheory.Langlands.LabelTensor

/-! Haar law for a regular label. -/

public section

namespace OAI.NumberTheory.Langlands.WireSys.SubRightAct

open MeasureTheory.Langlands

open _root_.MeasureTheory MeasureTheory.Measure

variable {C : Ac} [Tensor C] {S : WireSys C}
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {a : S.SubRightAct G} {X : C} {m : S.Label X G}

theorem RegularLabel.haar_law (h : a.RegularLabel m) :
    m.law = haarProb G := by
  have := m.law_prob h.pos
  have : IsMulRightInvariant m.law := by
    constructor
    intro g
    apply Measure.ext
    intro D hD
    have hg : a.eval g⁻¹ (m.cell D) = m.cell ((· * g) ⁻¹' D) := by
      rw [h.eval_cell, inv_inv]
    erw [Measure.map_apply (measurable_mul_const g) hD, Meter.law,
      Measure.smul_apply, Measure.smul_apply,
      m.measure_apply (measurable_mul_const g hD), m.measure_apply hD, ← hg,
      a.eval_of_mem _ (h.hasLabel D), Emb.rk_app, Emb.rk_app]
    rfl
  have : IsProbabilityMeasure m.law.inv :=
    (isProbabilityMeasure_map_iff measurable_inv.aemeasurable).mpr inferInstance
  have hh := eq_haarProb m.law.inv
  simpa using congrArg Measure.inv hh

end OAI.NumberTheory.Langlands.WireSys.SubRightAct
