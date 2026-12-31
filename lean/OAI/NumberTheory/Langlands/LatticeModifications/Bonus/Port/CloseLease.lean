module

public import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Lease
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.FullTestPaint
public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Sibling
import OAI.NumberTheory.Langlands.LatticeModifications.ZenithLaw.CloseNoon
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseEden
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Extension.Full

/-! # Leasing the official studio -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port

open Licence FullTest

attribute [local instance]
  ZenithLaw.proved haveCastLaw haveCanvasLaw haveEdenLaw FullTest.paintLaw

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable (P : Port K T)

theorem lease {p s d} (h : P.x.Age P.U p s d P.F P.m)
    {π} (a : (stock P π).Arsenal s)
    {m} {e : P.Extension} (cert : e.Certified) (z : P.Sibling m e) :
    Lease (studio P π) P.F.cone (P.F.light s) m (P.A.sec m) z.seeds := by
  exact (Extension.intoLease (ZenithLaw.polished h).toProduction.valid h.green cert
    (PaintLaw.armed P h a) z).1

end OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port
