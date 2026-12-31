module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Boreal
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.LyricFlatClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosurePlateau
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eiger.CodaBase
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eiger.Low
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ButtonClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.MeadowQP

/-!
# Activating the geometry for peak reading laws
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

theorem headwind (R : Roster) : Headwind R := by
  have := R.meadowQPTheorem
  have := AG.chartedAPI R.k
  exact {
    toPlateauAPI := plateauAPI R
    toLyricFlat := Deck.lyricFlat R
    chart := inferInstance
    meadow S := (MeadowQP.pqp _).charted
    vista S := Eiger.vistaAPI_closed S
    rock S := Eiger.rockAPI_closed S
    button := buttonAPI }

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC
