module

public import OAI.NumberTheory.Langlands.LMS.Stage.GaussianExtension.ExtensionAPI
import OAI.NumberTheory.Langlands.LMS.Stage.ExtensionExtraction
import OAI.NumberTheory.Langlands.LMS.Stage.HullProof
import OAI.NumberTheory.Langlands.LMS.JClosure
import OAI.NumberTheory.Langlands.LMS.HeightClosure
import OAI.NumberTheory.Langlands.LMS.Stage.RulerClosure
import OAI.NumberTheory.Langlands.LMS.Stage.StageUltraClosure
import OAI.NumberTheory.Langlands.Rack.LimitProof
import OAI.NumberTheory.Langlands.Row.RowUltraClosure
import OAI.NumberTheory.Langlands.LMS.CenterClosure
import OAI.NumberTheory.Langlands.LMS.DyadicKMClosure
import OAI.NumberTheory.Langlands.LMS.StabilizeClosure
import OAI.NumberTheory.Langlands.LMS.ConvolutionClosure
import OAI.NumberTheory.Langlands.Rack.Framed
import OAI.NumberTheory.Langlands.Row.RowLimitSpectators

namespace OAI.NumberTheory.Langlands.LMS.Stage

public theorem gaussianExtension : GaussianExtension := by
  let := LMS.jTheory.{0}
  let := LMS.haveHeight.{0,0}
  let := LMS.Stage.haveRuler.{0,0}
  let := LMS.Stage.haveUltra.{0,0}
  let := Rack.limitAPI
  let := Row.limitTheory.{0}
  let := centerAPI.{0}
  let := dyadicKMAPI.{0}
  let := haveStabilize.{0,0}
  apply extension_extraction
  refine hull_proof convolutionAPI ?_ fun e => Rack.preserves_framed e
  intro B _ _ D _ _ R h
  exact h.hasSpectators ⟨id, Filter.tendsto_id'.mpr UFrame.omega_le_atTop⟩

end OAI.NumberTheory.Langlands.LMS.Stage
