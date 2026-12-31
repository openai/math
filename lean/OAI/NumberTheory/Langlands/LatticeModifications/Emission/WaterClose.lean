module
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Ship
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.CloudYears.Ship.Harmony
import OAI.NumberTheory.Langlands.Serre.AbelClosure
import OAI.NumberTheory.Langlands.Wires.ExtensionClosure
import OAI.ArithmeticGeometry.Langlands.BrewProof
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.WidthClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.SummerLaw
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.DG.DeepClose
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout.ToolsProof
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open ArithmeticGeometry.Langlands

open Years

public theorem waterLaw : WaterLaw := by
  refine ⟨Serre.available, Wires.extensionKit, brew_proof, SummerLaw.proved,
    DG.moritaLaw, spanLaw, wireLaw, PIT.Rollout.tools, Price.InitialAPI.proved, ?_⟩
  intros _ _ _ _ _ _ _ _ _ _ _ _ _ h
  have := spanLaw
  have := DayLaw.proved
  have : CanvasLaw := SummerLaw.canvas
  have := CanvasLaw.sealLaw
  exact h.harmonize

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
