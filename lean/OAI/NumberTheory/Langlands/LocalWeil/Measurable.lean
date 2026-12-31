module

public import OAI.NumberTheory.Langlands.LocalWeil.LocalBasic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! Borel structure. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LocalWeil

variable (K : Type) [NontriviallyNormedField K] [LocalFld K]

noncomputable instance : MeasurableSpace (LocalWeil K) := borel _

instance : BorelSpace (LocalWeil K) := ⟨rfl⟩

end OAI.NumberTheory.Langlands.LocalWeil
