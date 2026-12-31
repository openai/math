module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Ignite.IgniteAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Boot.Combine
import OAI.NumberTheory.Langlands.GaloisReciprocity.SceneClosure

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

theorem Ignite.proved [PeriodRings] : Ignite := by
  let := haveScene
  exact Boot.ignite

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E
