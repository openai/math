module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.PictureApprox
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Precision
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Plate

/-!
# Precision rule for pictures

If every reading is unchanged at the energy budget covering all
window upgrades, the whole picture is unchanged.
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open MT EN

variable [SensorAPI] [ThreadAPI] [Bose.ReadAPI] [Bose.ChordAPI]
  {K : Type} [NormedField K] {T : Thermal K} (c : T.Calibrated)
  {G : Geo finiteKit} (C : Input T G) {L : Lab finiteKit} {q : ℕ}

include c

theorem Input.picture_precision {ι : Type} [Fintype ι]
    (p : Profile) {g : ι → Image} (hg : Images q g) {d} (hd : ∀ i, EnergyLE (g i) d)
    {y z : T.Tag → ι → L → K} (hy : T.Fresh q y) (hz : T.Fresh q z)
    (h : ∀ t i l, ‖y t i l - z t i l‖ ≤ Real.exp (-d)) :
    C.picture L p g y = C.picture L p g z := by
  unfold picture showPanel
  congr 1
  funext n
  rw [C.M.sensor_eq c L hy hz _ (hg.paint_band hy.q_pos n)
    (fun i => hg.energy (hd i) n) h]

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
