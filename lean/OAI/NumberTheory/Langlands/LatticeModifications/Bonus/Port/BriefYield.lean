module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.ShortDay.Brief
public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Embroidery
public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Yield
public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Pans
import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Unified
import OAI.NumberTheory.Langlands.LatticeModifications.SiestaLaw.BridgeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.LooseShort
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.FullTestShort
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.CloseGuys
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Gear.Calculus.CameraClosure

/-! # Yield for ShortDay -/

@[expose] public section

noncomputable section



namespace OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port
open FullTest

attribute [local instance]
  SiestaLaw.proved haveCanvasLaw haveCastLaw

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable (P : Port K T)

theorem briefEval {p s d} (h : P.x.ShortDay P.U p s d P.F P.m) :
    P.Embroidered s ∧ P.United s ∧ P.Pans s := by
  have v := h.briefVetted.production.valid
  have hall := (shortBundle P h).2
  have e := stitch v (SiestaLaw.coherent h)
    (fun π a => ((short P h).2.2.2 π a).toPair)
  exact ⟨e,e.united v (fun _ => hall.guy),develop (fun _ => shortL P h)⟩

theorem briefRun {p s d} (h : P.x.ShortDay P.U p s d P.F P.m)
    {π} (a : (stock P π).Arsenal s)
    {m} {e : P.Extension} (c : e.Certified) (z : P.Sibling m e) :
    P.Yield s π z := by
  obtain ⟨ch,w⟩ := shortLL P h
  exact harvest h.briefVetted.production.valid (SiestaLaw.green h)
    ((short P h).2.2.2 π a).toPair ch (w π a) c z

end OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port
