module

public import OAI.NumberTheory.Langlands.UnipMeasure
public import OAI.NumberTheory.Langlands.MGL.LocalDefs
public import OAI.NumberTheory.Langlands.StdCharacter
public import OAI.NumberTheory.Langlands.AddCharacter.LocalFourier

/-!
# Local measure on N\GL

Chosen with `localHaar` on GL and the product of self-dual measures (standard character)
on the upper unipotent. As with `qHaar`, represented on GL itself.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace OAI.NumberTheory.Langlands.MGL

variable (n : ℕ) (K : Type) [NontriviallyNormedField K] [LocalFld K]
  [MeasurableSpace K] [BorelSpace K]

/-- The local quotient measure by the upper unipotent. -/
abbrev unipLocalQ : Measure (MGL n K) :=
  qHaar (unip n K).subtype (unipHaar n (stdCharacter K).haar) (localHaar n K)

end OAI.NumberTheory.Langlands.MGL
