module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.HeckeFront.FrontGRH
import OAI.NumberTheory.Langlands.HeckeLFunctions.HeckeFront.Compare
import OAI.NumberTheory.Langlands.HeckeLFunctions.ZerosAndOpenStrip

/-!
# Hecke GRH via Paper 3
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.HeckeFront

theorem heckeGRH : HeckeGRH :=
  of_openStrip fun _ _ _ => heckeGRH_and_OpenStrip

end OAI.NumberTheory.Langlands.HeckeLFunctions.HeckeFront
