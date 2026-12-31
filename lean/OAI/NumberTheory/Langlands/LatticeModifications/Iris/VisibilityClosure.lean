module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Visibility
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Advance
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo.Applause
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo.Gate
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Bouquet
import OAI.NumberTheory.Langlands.RotorKit
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Companion

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

theorem visibility : Visibility := by
  have : SemiRotorKit.{0,0} := semiRotorKit
  constructor
  · intros; apply Halo.gate <;> assumption
  · intros; apply Halo.lift_pulse <;> assumption

theorem hasAdvance : Advance := by
  exact @advance haveLocale haveFans'

end OAI.NumberTheory.Langlands.LatticeModifications.Iris
