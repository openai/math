module

public import OAI.NumberTheory.Langlands.LatticeModifications.Headliner
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Suite.Raw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.PrivateEdition
import OAI.NumberTheory.Langlands.LatticeModifications.Festival.Close.Closure
import OAI.ArithmeticGeometry.Langlands.BranchClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopeTensor.EvalProfileTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Physical.PhysSlot
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Sound
import OAI.NumberTheory.Langlands.Digit.Closure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Sound
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sounding
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.TicketBooth
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.PaintClosure

namespace OAI.NumberTheory.Langlands.LatticeModifications.Festival

open ArithmeticGeometry.Langlands
open ArithmeticIntersections Arith Mixed Reel

attribute [local instance]
  Close.tunerAPI Close.festivalAPI boxBranchAPI Digit.api paintAPI

public theorem withEdition [HaveSun] [GenericKit.{0}] [VelocityKit.{0}]
    {B : Base} [B.Valid] {T : PlaceTower} {C u} {D : BX.Edition B T C u} {x : Suite.Raw B T}
    (hd : D.Valid) (hx : x.Valid) (hj : Marking.Joint (x.marking ⊔ editionMark D)) :
    ∃ (_ : SlopeTensor B.R) (f : Festival B T D.physical.atlas),
      f.Headliner ∧ f.house = D.physical ∧
        Marking.Sound (x.marking ⊔ editionMark D) := by
  have sound : Marking.Sound (x.marking ⊔ editionMark D) :=
    (hx.archive.sound.sup
        (hx.flow.sound.sup (Persistence.Portable.sound hx.physical))).sup
      (hd.sound_of_literal hd.archive.sound)
  have hq := hd.physical
  have := SlopeTensor.proved B.R
  have := hq.lift
  refine ⟨inferInstance, D.physical.screen.festival D.physical.lift, {
    lift := hq.lift, screen := hq.screen, rate := hq.rate, slot := hq.screenAt
    ready p _ := FestivalAPI.ready _ hq.screen hq.rate (Set.mem_univ _)
    tickets := ?_ }, rfl, sound⟩
  have he : D.physical.marking ≤ editionMark D := le_sup_right.trans le_sup_left
  exact ⟨x.spindle, x.flow, x.marking ⊔ editionMark D, x.archive,
    hx.spindle, hx.flow, hx.archive, x.flow_le.trans le_sup_left, he.trans le_sup_right,
    sound, hj, hj.mono (sup_le (x.archive_le.trans le_sup_left) le_rfl)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Festival
