module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Thins.Attain

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Census
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.World
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.TokenCard

/-!
# Coefficients and field classification
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas

open Sites Shape

variable {k : Type} [Field k]
variable {C : Canvas k} [GalCompact C.K] [Stabilizers C.K]

/-- The standard span has universal torsors with the prescribed
comparison groups and coefficient pullbacks, and the prescribed
classification of fields and occurrence of coefficients. -/
structure Registry (L : C.Card) : Prop where
  universal : L.label.Universal
  tags : L.Tags
  simple (i : Shape) : ok i left → SimpleSite (C.sheet.obj (index _ i))
  world : C.World
  thins : C.Thins
  census : C.Census

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas
