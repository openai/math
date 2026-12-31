module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Yield
public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Pans
public import OAI.NumberTheory.Langlands.LatticeModifications.LicenceReader
import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Extension.Full
import OAI.NumberTheory.Langlands.LatticeModifications.SunDial
import OAI.NumberTheory.Langlands.LatticeModifications.ZenithLaw.CloseNoon
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.CloseEden
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Gear.Calculus.CameraClosure
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.LooseClosure

/-! # Age yield -/

@[expose] public section

noncomputable section



namespace OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port
open Licence FullTest

attribute [local instance]
  ZenithLaw.proved haveCanvasLaw haveCastLaw haveEdenLaw paintLaw paintLawLL

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable (P : Port K T)

theorem run {p s d} (h : P.x.Age P.U p s d P.F P.m)
    {π} (a : (stock P π).Arsenal s)
    {m} {e : P.Extension} (c : e.Certified) (z : P.Sibling m e) :
    P.Yield s π z := by
  obtain ⟨ch,w⟩ := PaintLawLL.launch P h
  exact harvest (ZenithLaw.polished h).toProduction.valid h.green
    (PaintLaw.armed P h a) ch (w π a) c z

theorem pans {p s d} (h : P.x.Age P.U p s d P.F P.m) :
    P.Pans s := by
  exact develop (fun π a => ((PaintLawLL.launch P h).2 π a).pair)

theorem glider {p s d} (h : P.x.Age P.U p s d P.F P.m) :
    P.Glider s := by
  exact (P.pans h).glider

end OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port
