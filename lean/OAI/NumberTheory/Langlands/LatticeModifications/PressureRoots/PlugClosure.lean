module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Word.Plug
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.VaporClosure

import OAI.NumberTheory.Langlands.LatticeModifications.PlugProof
import OAI.NumberTheory.Langlands.LatticeModifications.Diadem.Match
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureScreen
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.BonfireClosure
import OAI.NumberTheory.Langlands.AG.Concrete.BlowupClosure

/-! Incidence cycle for pressure Gazette. -/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots

open scoped AG.Concrete Concrete

public theorem plug
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {w : Word l}
    {Λ : Lab S p} {min : Wall.Threshold}
    (gaz : Gazette w Λ min) : w.Plug min := by
  have := Wall.screenAPI w.engine
  have := Closure.bonfireAPI w.engine
  exact plug_make (fun D op => D.spark op) gaz

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
