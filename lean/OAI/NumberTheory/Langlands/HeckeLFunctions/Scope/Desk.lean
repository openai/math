module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Flares.Array
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Console
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.FrameScreen
public import OAI.NumberTheory.Langlands.FundamentalCurve.Induced
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Pencil
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Heat

/-!
# Framing each color
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Scope

open scoped Ac
open FundamentalCurve Shadow

variable {C : Ac.{0}} [Tensor C] {S : Scope C} {k : Type} [Field k]

abbrev Label (S : Scope C) := {X : S.cat // 0 < S.rank (X := X) (Y := X) (aid X)}

structure Desk (S : Scope C) (k : Type) [Field k] where
  scalar : Scalars C k
  pool : Pool S.Label

namespace Desk

variable (D : S.Desk k)

abbrev console := Console.chosen D.pool Subtype.val
  (fun a X => S.i.map (tScalar (D.scalar a) X))

abbrev m := D.console.model
abbrev put := D.console.put

variable (b : S.Beam)

abbrev W := b.W D.scalar
abbrev F : (D.W b).Frame D.m := ⟨D.put⟩
abbrev s := (D.F b).induced
abbrev meter := (D.s b).meter k

structure Fits : Prop where
  valid : b.Valid
  laws : (D.W b).Laws
  stable : (D.F b).screen.Stable
  good : (D.F b).Good (D.s b)
  pencils : D.m.Pencils
  play : Scores.Play D.m (D.s b)
  regular : (D.meter b).Regular

structure Warm : Prop where
  carries : (D.meter b).Carries (D.meter b).height
  heats : (D.F b).Heats (D.s b)

variable {n : ℕ} (r : S.Flares n)

structure Family : Prop where
  valid : r.Valid
  all : D.Fits r.total
  fit i : D.Fits (r.beam i)
  warm i : D.Warm (r.beam i)

end Desk

end OAI.NumberTheory.Langlands.HeckeLFunctions.Scope
