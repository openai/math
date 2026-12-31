module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stable
public import OAI.NumberTheory.Langlands.FundamentalCurve.Frame

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires

open Shadow

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}
variable {P : Pool W.Live} {d : Model k P}

abbrev Frame.screen (F : W.Frame d) : Screen (C := W.C) Subtype.val d :=
  ⟨F.put⟩

