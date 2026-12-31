module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thick.Loom.CalcAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.Thick.Loom.CalcProof
import OAI.NumberTheory.Langlands.LMS.JClosure
import OAI.NumberTheory.Langlands.EN.JointClosure
import OAI.NumberTheory.Langlands.Arrows.AtlasPrismClosure
import OAI.Combinatorics.Langlands.FlagLayerClosure
import OAI.NumberTheory.Langlands.LMS.HeightClosure

/-!
# Posting a loom row to a grade block: closure
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thick.Loom

open Combinatorics.Langlands

public theorem calcTheorem : Calc := by
  let := LMS.jTheory.{0}
  let := EN.emJointTheorem
  let := Arrows.atlasPrismTheorem
  let := flagLayerTheorem.{0}
  let := LMS.haveHeight.{0,0}
  exact calc_of

end OAI.NumberTheory.Langlands.WeightMonodromy.Thick.Loom
