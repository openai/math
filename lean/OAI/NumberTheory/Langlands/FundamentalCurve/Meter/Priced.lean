module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MeterBasic

/-! # A bundled hypothesis on meters -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Meter

variable {k L : Type} [Field k] [Ring L] [Algebra k L]

/-- Meter regular with total prices. -/
structure Priced (m : Meter k L) : Prop where
  regular : m.Regular
  carries : m.Carries m.height

end OAI.NumberTheory.Langlands.FundamentalCurve.Meter
