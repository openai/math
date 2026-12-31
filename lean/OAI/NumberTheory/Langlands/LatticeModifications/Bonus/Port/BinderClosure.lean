module
public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Binder
import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Eaves.Bind
import OAI.NumberTheory.Langlands.LatticeModifications.Rich
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.CloseCrossing
import OAI.NumberTheory.Langlands.LatticeModifications.Domestic
import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Extension.Full
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.EarlyBird
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Wheeling
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.GridClosure
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseStone
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Close
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.CloseEden
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Gear.Calculus.CameraClosure
import OAI.NumberTheory.Langlands.DG.DeepClose

/-! # Binder -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port
open _root_.CategoryTheory DG Pair.Illum Emission Supply PIT Licence FullTest

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable (P : Port K T) (s : ℕ → ℕ) (π : (I → Tokens) → Prop)

variable {s π}

attribute [local instance]
  DayLaw.proved Forge.burstLaw Forge.wheelLaw gridLaw
  bareHand openWater keystoneLaw Upper.close haveCastLaw haveCanvasLaw
  haveEdenLaw paintLaw roofLaw

theorem eavesBinder {p d} (age : P.x.Age P.U p s d P.F P.m)
    (a : (stock P π).Arsenal s) : P.Binder s π := by
  have c := crossing P age a
  refine ⟨Eaves.permits c,?_⟩
  intro Y y m e cert z x w
  have v := age.prod.valid
  have b := PaintLaw.freeArsenal P age
  have muffs := makeMuffs v age.hedge_basic.coherent (fun _ => PaintLaw.armed P age)
  obtain ⟨l,d⟩ := Extension.intoLease v age.green cert (PaintLaw.armed P age b) z
  obtain ⟨t⟩ := (l.stretches d rfl y).canonical.watch
  exact Eaves.compare c muffs a b
    ⟨⟨_,age.eavesJoin⟩,P.F.axis_licence age.eavesAxis.some,rfl⟩ y cert x w t

end OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port
