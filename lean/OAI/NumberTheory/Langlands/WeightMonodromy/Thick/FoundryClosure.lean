module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thick.FoundryAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.Thick.FoundryProof
import OAI.NumberTheory.Langlands.WeightMonodromy.Fold.DeskClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Pressure.PressureClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Pressure.SpoolProof
import OAI.NumberTheory.Langlands.WeightMonodromy.Fold.SubfieldSplit
import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Closure
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.ConstructClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Jets.Closure
import OAI.NumberTheory.Langlands.WeightMonodromy.Jets.FiniteClosure
import OAI.Geometry.Langlands.RecognitionClosure
import OAI.NumberTheory.Langlands.EN.JointClosure
import OAI.Combinatorics.Langlands.FlagLayerClosure
import OAI.NumberTheory.Langlands.EN.UltraClosure

/-!
# Foundry closure
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thick

open Combinatorics.Langlands Geometry.Langlands

attribute [local instance]
  EN.ultraResults Fold.deskResults MT.inputAPI MT.opticAPI Jets.entry Jets.closeup Jets.results
  Pulse.certificationAPI recognitionAPI EN.emJointTheorem flagLayerTheorem
  Fold.Pressure.spoolAPI Fold.Pressure.theoremAPI

theorem foundryAPI : FoundryAPI := by
  apply foundryProof
  intros _ _ _ _ _ _ _ hf hi
  exact Fold.Ink.coarseProxy_of_subfields hf hi

end OAI.NumberTheory.Langlands.WeightMonodromy.Thick
