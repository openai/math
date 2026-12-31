module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.FrameAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Placement
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Slots
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.ED.LocalAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.HuePost
import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.SlotEnd

/-!
# Closing specialization APIs

Takes as inputs division laws, pencil extension and concentration.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spec

open ED

theorem frameAPI [Division] [Division.Laws] [PencilExtension.{0}] :
    FrameAPI := by
  exact frameProof

theorem calibration [Division] [Division.Laws] [PencilExtension.{0}] [Concentration] :
    Calibration := by
  exact calibrationProof

theorem slotAPI [Division] [Division.Laws] [PencilExtension.{0}] [Concentration] :
    SlotAPI := by
  exact slotProof

end OAI.NumberTheory.Langlands.FundamentalCurve.Spec
