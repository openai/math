module
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Auxiliary
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Forecast
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.AuxResult
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.WeatherProof
import OAI.NumberTheory.Langlands.GaloisReciprocity.Defect

/-! Unconditional auxiliary recurrence; Weather reduction. -/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

private theorem sub : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.AuxiliaryRecurrence.PayAdd := by intros S X p A F G; exact p.pay_add_le

public theorem auxiliary : Auxiliary := auxiliary_of_add sub

public theorem weatherProof : WeatherProof := weather_of_add sub

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
