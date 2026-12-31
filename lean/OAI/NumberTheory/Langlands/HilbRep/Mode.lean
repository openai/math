module

public import OAI.NumberTheory.Langlands.HilbRep.Isotypic
public import OAI.NumberTheory.Langlands.TimeMode.Mode

/-! Isotypic subspaces at time modes. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HilbRep

variable {K : Type*} [Group K] [TopologicalSpace K] (H : HilbRep (TimeGroup K))

abbrev mode (p : TimeMode K) := H.Isotypic p.urep

def DenseModes : Prop :=
  Dense ((⨆ p, H.mode p : Submodule ℂ H) : Set H)

end OAI.NumberTheory.Langlands.HilbRep
