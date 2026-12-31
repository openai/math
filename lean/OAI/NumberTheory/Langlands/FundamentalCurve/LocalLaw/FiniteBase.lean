module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Edges
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Hypotheses

/-!
# Finite times
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open Set Filter Topology _root_.MeasureTheory
open scoped ENNReal Pointwise
variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]

variable (D) in
def times : AddSubgroup ℝ where
  carrier := range (time : D → ℝ)
  zero_mem' := ⟨1,time_one⟩
  add_mem' := by rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩; exact ⟨x*y,time_mul ..⟩
  neg_mem' := by rintro _ ⟨x,rfl⟩; exact ⟨x⁻¹,time_inv ..⟩

def tick (x : D) : times D := ⟨time x, ⟨x,rfl⟩⟩

@[simp] lemma coe_tick (x : D) : (tick x : ℝ) = time x := rfl

lemma continuous_tick : Continuous (tick (D := D)) :=
  continuous_time.subtype_mk _

@[simp] lemma time_ker (l : kerTime D) : time (l : D) = 0 := l.property

@[simp] lemma scale_ker (l : kerTime D) : scale (l : D) = 1 := by simp [scale]

@[simp] lemma tick_ker (l : kerTime D) : tick (l : D) = 0 := Subtype.ext l.property

variable (D) in
abbrev AtPrime := Fact (FiniteHyp D)

variable [AtPrime D]

variable (D) in
lemma finiteHyp : FiniteHyp D := Fact.out

scoped instance : DiscreteTopology (times D) := by
  rw [show times D = AddSubgroup.zmultiples (period D)
    from SetLike.coe_injective (finiteHyp D).range_time]
  infer_instance

lemma period_pos : 0 < period D := (finiteHyp D).period_pos

lemma isClopen_slice (t : ℝ) : IsClopen (slice (D := D) t) :=
  (isClopen_discrete {s : times D | s.val = t}).preimage continuous_tick

lemma isOpen_kerTime : IsOpen (kerTime D : Set D) :=
  (isClopen_slice 0).isOpen

lemma finite_allowed (p q : ℝ) : allowed (D := D) p q = univ := by
  simp [allowed, (period_pos (D := D)).ne']

lemma NTest.finite_allowed {f : D → ℝ} (hf : NTest univ f) (p q : ℝ) :
    NTest (allowed p q) f := by
  rw [LocalLaw.finite_allowed]; exact hf

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
