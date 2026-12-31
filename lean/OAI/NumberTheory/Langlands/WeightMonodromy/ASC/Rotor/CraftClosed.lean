module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Craft
public import OAI.NumberTheory.Langlands.Period.Closure
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Showcase
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Light
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen.Valid.ScreenBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Valid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Excess
import OAI.ArithmeticGeometry.Langlands.ZpMatRep.RedBoundsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveSunClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Closure
import OAI.NumberTheory.Langlands.PNT.Disc
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorClosure
import OAI.NumberTheory.Langlands.LMS.JClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MinClosure
import OAI.Combinatorics.Langlands.FlagLayerClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Passive.SensorAPI.SensorClosure
import OAI.NumberTheory.Langlands.EN.JointClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.WindPayAPI.WindPayClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.WindCostAPI.WindCostClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.KernelDiffAPI.KernelDiffClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.ShelfAPI.ShelfClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.SpindleWireAPI.SpindleWireClosure
import OAI.NumberTheory.Langlands.BaseFormCompleteAPI.FormCompleteClosure
import OAI.NumberTheory.Langlands.Digit.Closure

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticGeometry.Langlands Combinatorics.Langlands

open scoped Period.Canonical
open ArithmeticIntersections Arith GaloisReciprocity Meters

theorem craft : Craft := by
  have := ZpMatRep.redBounds
  have := haveSun
  have := Lift.globalLift
  have := PNT.pDiffLaws
  have := ChargeTensorAPI.proved
  have := LMS.jTheory.{0}
  have := haveMinimize
  have := flagLayerTheorem.{0}
  have := Passive.SensorAPI.proved
  have := EN.emJointTheorem
  have := Winding.WindPayAPI.proved
  have := Winding.WindCostAPI.proved
  have := Winding.KernelDiffAPI.proved
  have := Winding.ShelfAPI.proved
  have := Winding.SpindleWireAPI.proved
  have := BaseFormCompleteAPI.proved
  have := Digit.api
  refine showcase (fun B _ => ⟨B.formComplete, inferInstance⟩) ?_
  intro B _ T
  obtain ⟨s, d, N, G, M, hs, hd, hG, hM, joint⟩ := Mixed.light B T
  refine ⟨s, d, N, G, M, hs, hd, hG, hM, joint, fun p => ?_⟩
  have : N.Blue := GLift.Sound.blue G
  exact Physical.valid (hM.good_prime (Set.mem_univ p)) hM.pos (hM.rate_loc (B.prime p))

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
