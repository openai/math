module

public import OAI.NumberTheory.Langlands.HilbRep.TimeDecomp.Decomp
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Freq

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wave

variable {K : Type*} [Group K] [TopologicalSpace K] [MeasurableSpace K] [Wave K]

/-- The wave frequencies are realized as multiplicities. Hypothesis of Theorem 48.2.1. -/
class Realizes (H : HilbRep (TimeGroup K)) : Prop where
  unitary : H.Unitary
  exists_decomp : ∃ d : H.TimeDecomp, ∀ m : TimeMode K, freq m.1 {m.2} = d.mult m

variable (H : HilbRep (TimeGroup K)) [Realizes H]

def decomp : H.TimeDecomp :=
  (Realizes.exists_decomp (H := H)).choose

lemma freq_eq_mult (m : TimeMode K) : freq m.1 {m.2} = (decomp H).mult m :=
  Realizes.exists_decomp.choose_spec m

end OAI.NumberTheory.Langlands.FundamentalCurve.Wave
