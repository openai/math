module

public import OAI.NumberTheory.Langlands.Lab.Parts

/-!
# A choice of finite product label

A finite-indexed family of labels can be packed into one label in
the kit. When the choice does not matter use `Lab.pack`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Lab

variable {K : LabelKit} {ι : Type*} [Finite ι]

/-- Finite product. -/
def pack (A : ι → Lab K) : Lab K :=
  (Parts.exists_parts A).choose

/-- Product coordinates. -/
def Parts.pack (A : ι → Lab K) : Parts (pack A) A :=
  Classical.choice (Parts.exists_parts A).choose_spec

end OAI.NumberTheory.Langlands.Lab
