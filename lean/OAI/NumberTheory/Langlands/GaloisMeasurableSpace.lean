module

public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Measurable structure on Galois groups

Use Borel sets for the Krull topology.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

variable {K : Type*} {L : Type*} [Field K] [Field L] [Algebra K L]

instance : MeasurableSpace Gal(L/K) := borel _

instance : BorelSpace Gal(L/K) := ⟨rfl⟩

end OAI.NumberTheory.Langlands
