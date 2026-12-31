module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lumen
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.LumenOrder
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.LumenAux.Luminosity
import OAI.NumberTheory.Langlands.RotorKit

/-! Lumen kit closure. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

public theorem lumenKit : LumenKit := by
  have : RotorKit.{0,0} := rotorKit
  constructor
  intro B p l h w
  let r : l.palet.Realization :=
    ⟨w.T, w.scales, w.m, fun Y _ A => Lamp.wr_cylinder h w A Y⟩
  have c : l.palet.ColumnMono := fun e => Lamp.LumenAux.passive_mono h w l e
  exact {
    beats := l.palet.beats_of_rated r.gate c
    free := Lamp.LumenAux.wrapped_free h w
    rectangle := Lamp.LumenAux.rectangle_cover h w }

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
