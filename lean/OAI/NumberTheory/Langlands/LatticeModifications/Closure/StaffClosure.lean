module
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna.Chalet.Logfire
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Beacon.Lockstep
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna.Cloche

import OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff.Range
import OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff.Refill
import OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff.Backstop.Tip
import OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff.Premiere
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Garland.CafeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Close.EchoClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CloseBox.ShelfClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.VitalClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.ParadeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna.Backed.CapsidClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna.Backing
import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.TollBridgeClosure

/-! Hot warranty of chalet. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Closure
open Point
open Supply MGL
variable [GenericKit.{0}] {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {B : Backdrop} {hub : Col} {f : Face} {t : Tuner}
    {a a' : Antenna S B hub f t} [VelocityKit.{0}] [Serre.Available.{0}]

theorem warm (left : a.o.Lockstep a.l) (right : a'.o.Lockstep a'.l)
    (pair : a.Matched a') : a.chalet.Warm a' := by
  have := haveTrajectory
  have := haveLocale
  have := Campaign.warrantLaw_supply.{0,0}
  have := FieldSetup.Garland.transferAPI
  obtain ⟨c,parade⟩ := exists_parade a.l
  obtain ⟨d,acc,ht⟩ := Staff.premiere a.s parade
  obtain ⟨R,record⟩ := ht.play
  have back : Staff.Backstop left d :=
    ⟨⟨c,parade.toRadiant,acc⟩,
      CloseBox.shelfLawDivided left.rigorous left.sweep left.hd left.strong _,
      vital left.rigorous left.sweep left.strong _⟩
  have la : a.Backed := Antenna.backed left
  refine Staff.range record (fun _ _ => back.sign ht) left.hd S.roofs ?_
    la.soundWaves (la.torchMasks (Antenna.backed right) pair)
  filter_upwards [Rates.Close.setup_mimeLaw t S.chassis, Staff.refill S.Idx t]
    with x mime ink
  exact ⟨⟨HaveKinematics.laws _,a.l.detection,S.okLie⟩,
    fun i _ => mime (left.member i).choir,ink⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Closure
