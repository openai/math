module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Join
public import OAI.NumberTheory.Langlands.LatticeModifications.EntryNoon
import OAI.NumberTheory.Langlands.LatticeModifications.SunDial
import OAI.NumberTheory.Langlands.LatticeModifications.ZenithLaw.CloseNoon
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseEden

/-! # Horizontal resolution closure -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port
open Emission Supply

attribute [local instance]
  ZenithLaw.proved haveCastLaw haveCanvasLaw haveEdenLaw

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable {P : Port K T}

theorem join_resolves {p s d} (h : P.x.Age P.U p s d P.F P.m) (m : Seal.Mode) :
    (P.A.gen m).Resolves P.join := by
  exact join_witness (h.green m).basic.coherent (ZenithLaw.polished h).toProduction.valid m

end OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port
