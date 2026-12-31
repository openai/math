module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Stage
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Make
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.NumberTheory.Langlands.Meter.Law
import OAI.NumberTheory.Langlands.WireSys.SubRightAct.RegularLabel.RegularLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic

/-!
# Any cover carries marker and correlations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Make

open ArithmeticIntersections Arith WireSys Set Filter _root_.Topology TimeGroup
open scoped Ac


variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {B : Base} [B.R.NeutralTensor]
variable {D : B.R.wires.SubRightAct (TimeGroup G)}

theorem stage (hd : IsCover B D) :
    ∃ C, Nonempty (Stage B D C) := by
  obtain ⟨C,m,hc,hm⟩ := hd.regular
  have : D.fiber.sub.sys.Complete := hd.complete
  have hf : D.fiber.IsContinuous :=
    hd.continuous.comp _ (continuous_const.prodMk continuous_id)
  have tags := fun (A : B.R.N) (Y : B.R.wires.pred A) =>
    sub_tag D.fiber hf hm Y
  choose! tag spec using tags
  have hv : ∀ E, m.measure.real E = vol E := fun E => by
    rw [m.measureReal_eq_mul_law, hm.haar_law]
    simp [hc, vol]
  refine ⟨C, ⟨⟨hd, ?_, m.cell, m.cell_empty, m.cell_univ, hm.hasLabel,
    ?_, m.cell_union, m.cell_inter, hm.eval_cell, tag, ?_, ?_, ?_⟩⟩⟩
  · exact (Sb.rk_top (B.R.ofN C).gen).symm.trans hc
  · intro E he
    rw [← hv, MeasureTheory.Measure.real, m.measure_apply he,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (rk_mono bot_le))]
    simp
  · intro A Y hy
    change B.D.sub.mem (tag A Y)
    rw [← hd.fix]
    exact (spec A Y hy).1
  · intro A Y E hy he
    have h := ((spec A Y hy).2 E he).1
    rw [wires_lcyl, hv] at h
    exact h
  · intro A Y E ε k hy he h
    have g := ((spec A Y hy).2 E he).2 k ε h
    rw [wires_lcyl, TensorPP.rect, wires_cyl, wires_lcyl, hv] at g
    exact g

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Make
