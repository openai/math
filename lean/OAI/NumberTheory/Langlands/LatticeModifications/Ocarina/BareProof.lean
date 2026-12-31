module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ocarina.BareLaw.Bare
public import OAI.NumberTheory.Langlands.LatticeModifications.Ocarina.Podium
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Recital
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.Crest
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw

/-! # Patrons on bare years -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Ocarina
open Law PIT

variable [OpenWater] [HarborCore] [CastLaw] [Rollout.Tools] [CanvasLaw]
  [RankGenerationAPI] [ModelAPI] [PortCriterion]
  (N : Ac.{0}) [Tensor N] [Abel N] [Measured N] [TensorMeasured N]
  [AllLengths N] [PiccoloLaw N]

theorem bareLaw [DayLaw] [Forge.BurstLaw] [Bare.Hand] : BareLaw N := by
  constructor
  intro _ I K _ T x U u F m k s b j d h c
  let f := (x.stage U).folio F m
  have op : f.Open := ⟨h.keystone.guard, h.scenery.regionSeed⟩
  have : f.U.CI := u
  have law := license h.keystone
  let seat := Desk.listenGlass law (glass h.dock) (everything h.dock)
  exact PiccoloLaw.patron (F := f)
    (Folio.recital seat (by exact le_rfl) law.valid.toAdmits h.prod op s) c

end OAI.NumberTheory.Langlands.LatticeModifications.Ocarina
