module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stable

/-!
# Panels: reading arrows on a screen
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Scope

open FundamentalCurve.Shadow
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {V : Type}

structure Panel (S : Scope C) (k : Type) [CommRing k] (b : Pool V) (L : V → C) where
  model : Model k b
  screen : Screen (fun v => S.i (L v)) model
  stable : screen.Stable

namespace Panel
variable {S : Scope C} {k : Type} [CommRing k] {b : Pool V} {L : V → C}
  (F : S.Panel k b L)

abbrev put (w : b.Word) (f : S.A (w.objAt L) (w.objAt L)) : F.model.R :=
  F.screen.put w f

end Panel

end OAI.NumberTheory.Langlands.HeckeLFunctions.Scope
