module

public import OAI.NumberTheory.Langlands.TimeGroup.Measure
public import OAI.NumberTheory.Langlands.TimeGroup.Incl
public import Mathlib.GroupTheory.Index

/-! Open subgroups and their time groups. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Topology

namespace OAI.NumberTheory.Langlands.TimeGroup

variable {K : Type*} [Group K] [TopologicalSpace K] (H : OpenSubgroup K)

theorem measurableEmbedding_incl [MeasurableSpace K] [BorelSpace K] :
    MeasurableEmbedding (incl H) :=
  (isOpenEmbedding_incl H).measurableEmbedding

variable {E : Type*} [Zero E]

/-- Extension by zero. -/
def extend (f : TimeGroup H → E) : TimeGroup K → E :=
  Function.extend (incl H) f 0

@[simp] theorem extend_incl (f : TimeGroup H → E) (x) :
    extend H f (incl H x) = f x :=
  (isOpenEmbedding_incl H).injective.extend_apply _ _ _

theorem extend_eq_zero (f : TimeGroup H → E) {z} (hz : z.2 ∉ H) :
    extend H f z = 0 := by
  exact Function.extend_apply' _ _ _ (mt (mem_range_incl H z).mp hz)

@[simp] theorem extend_one (f : TimeGroup H → E) : extend H f 1 = f 1 := by
  simpa only [map_one] using extend_incl H f 1

/-- Restriction multiplied by index. -/
def subMeasure [MeasurableSpace K] (μ : Measure (TimeGroup K)) : Measure (TimeGroup H) :=
  H.index • μ.comap (incl H)

end OAI.NumberTheory.Langlands.TimeGroup
