module

public import OAI.NumberTheory.Langlands.HeckeChar.Euler
public import OAI.NumberTheory.Langlands.EulerData.LFuncDefs

/-! Hecke nonvanishing on the boundary (unconditional). -/

public section

namespace OAI.NumberTheory.Langlands.PNT

open Langlands

class HeckeBoundary : Prop where
  completed {F : Type} [Field F] [NumberField F] {χ : HeckeChar F}
    (hu : χ.IsUnitary) {s : ℂ} (hs : 1 ≤ s.re) :
    χ.euler.completed.ord s ≤ 0
  uncompleted {F : Type} [Field F] [NumberField F] {χ : HeckeChar F}
    (hu : χ.IsUnitary) {s : ℂ} (hs : 1 ≤ s.re) :
    χ.euler.L.ord s ≤ 0

end OAI.NumberTheory.Langlands.PNT
