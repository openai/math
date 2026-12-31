module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.PressureTheorem.LocalAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.FareLaw.LawAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Pump
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.WordRank
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Gallery
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalConvolution.EvalConvClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.SlotLossAPI.SlotLossClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Excess
import OAI.NumberTheory.Langlands.Digit.Closure
import OAI.ArithmeticGeometry.Langlands.BranchClosure
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.Rack.TransferClosure
import OAI.Geometry.Langlands.RecognitionClosure
import OAI.NumberTheory.Langlands.Tilt.TiltClosed
import OAI.NumberTheory.Langlands.Study.LineFacts

/-!
# From fare law to pressure (closure over dependencies)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure

open ArithmeticGeometry.Langlands Geometry.Langlands

open ArithmeticIntersections Arith

theorem pressure_from_fare [Annuli.Pricer] (f : FareLaw) : PressureTheorem := by
  have := EvalRank.proved
  have := EvalConvolution.proved
  have := haveGroupingKit
  have := Price.SlotLossAPI.proved
  have := Digit.api
  have := boxBranchAPI
  have := Rack.natTransferWorks.{0,0}
  have := wordRankLaw
  have := recognitionAPI.{0}
  have := fruitLaw
  have : LineReady := ⟨fun p => ⟨Study.line (TiltK p),
    ⟨(Study.lineFacts _).admissible,isOpen_univ,Set.Subset.rfl⟩,Study.line_regOn_id⟩⟩
  exact pump f

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure

