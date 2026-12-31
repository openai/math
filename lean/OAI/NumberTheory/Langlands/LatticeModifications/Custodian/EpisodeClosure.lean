module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Sleeve
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Register.EraProfit
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Register.Securities
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Window.SleeveFit

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

theorem episodeKit : EpisodeKit := by
  exact ⟨Register.securities, fun w d => d.earns w⟩

theorem raiseKit : RaiseKit := by
  exact ⟨fun w h auth => Register.raise w h auth⟩

theorem sleeveKit : SleeveKit := by
  exact ⟨fun lum v => Window.sleeve v _ lum⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
