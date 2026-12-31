module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.SparkLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Ignite
import OAI.NumberTheory.Langlands.LatticeModifications.Test.MakeLaunchpad
import OAI.NumberTheory.Langlands.LatticeModifications.ClosePush
import OAI.NumberTheory.Langlands.LatticeModifications.Test.CloseSlab
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SunnyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CloseMint
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.DG.DeepClose

/-! # Spark activation -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller

attribute [local instance]
  havePushLaw Test.slabLaw
  PIT.GlimmerAPI.proved PIT.ReliefAPI.byGlimmer
  haveCoinLaw haveCastLaw DG.moritaLaw DG.roofLaw

theorem haveSparkLaw : SparkLaw := by
  constructor
  intro I D σ _ _ R S P M B b h n v Y r y a d
  exact Wall.Counter.ignite Test.launch h v y a d

end OAI.NumberTheory.Langlands.LatticeModifications.Teller
