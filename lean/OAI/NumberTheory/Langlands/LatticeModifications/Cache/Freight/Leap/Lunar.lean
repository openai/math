module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tour
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.LibrationRise

/-! Moon paths. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

abbrev Leap (M : Machine I) (a b : Aglet I) := Shoot M (a.root _) (b.root _)

abbrev Leap.jump : Tour.View (Leap M) (Shoot M) where
  obj a := a.root _
  edge f := f

