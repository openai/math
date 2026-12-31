module

public import OAI.NumberTheory.Langlands.LatticeModifications.Paid
public import OAI.NumberTheory.Langlands.LatticeModifications.Ocarina.Podium
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Recital
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.DepositAPI

/-! # Patrons on paid scenes -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Ocarina
open Law PIT

variable [OpenWater] [HarborCore] [CastLaw] [Rollout.Tools] [CanvasLaw]
  [RankGenerationAPI] [ModelAPI] [PortCriterion]
  (N : Ac.{0}) [Tensor N] [Abel N] [Measured N] [TensorMeasured N]
  [AllLengths N] [PiccoloLaw N]

theorem paidLaw [Teller.DepositLaw] : PaidLaw N := by
  constructor
  intro _ I K _ T R S x U F m p Q D b j k s h c
  obtain ⟨_,a⟩ := h.age
  have served := h.served
  have op : D.paint.sheet.Open := ⟨served.keystone.guard, a.scenery.regionSeed⟩
  have : D.paint.sheet.U.CI := h.ci
  have law := license served.keystone
  exact PiccoloLaw.patron (Folio.recital
    (Desk.listenAmber law) (by exact le_rfl)
    law.valid.toAdmits served.polished.toProduction op s) c

end OAI.NumberTheory.Langlands.LatticeModifications.Ocarina
