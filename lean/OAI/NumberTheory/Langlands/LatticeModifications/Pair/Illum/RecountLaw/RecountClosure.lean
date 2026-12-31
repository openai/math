module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Recount

import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Applause
import OAI.NumberTheory.Langlands.LatticeModifications.Spring.Spring
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout.ToolsProof
import OAI.NumberTheory.Langlands.Law.CoreClosure
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.RideLaw.RideProof
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.TimeLaw.TimeClosure
import OAI.NumberTheory.Langlands.Calibration.PanelLitAPI.PanelClosure
import OAI.NumberTheory.Langlands.Calibration.LocalClosure

/-! # Recounting -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

public theorem RecountLaw.proved : RecountLaw := by
  have := Spring.canvas
  have := Spring.cast
  have := PIT.Rollout.tools
  have := DayLaw.proved
  have := RideLaw.proved
  have := Lab.BookLaw.proved
  have := TimeLaw.proved
  have : InvitationLaw :=
    ⟨fun join => ⟨Calibration.PanelLitAPI.proved join, Calibration.local_closed join⟩⟩
  exact recount

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

