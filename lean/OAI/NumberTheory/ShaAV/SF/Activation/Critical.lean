module

public import OAI.NumberTheory.ShaAV.SF.Activation.Scene
public import OAI.NumberTheory.ShaFiniteness.Activation.Critical

/- Modified from ShaFiniteness.Activation.Critical; see also credits in ShaFiniteness. -/

/-!
# Costs in the critical slot
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Activation.SceneV

open OAI.NumberTheory.RankCircuits EC ParamV Stage OAI.NumberTheory.HeckeWeil.AR

variable [TapeTheory] [FlagTheory.{1}]
variable {u : ParamV} {d : ActDataV u} (c : SceneV d)

abbrev critical := c.P.can (actSlot c.q).width

lemma funded : c.critical.Funded := c.S.deg_le_ordinary _

lemma goodCost : GoodCost c.critical.stock c.critical.debt :=
  c.funded.goodCost

end OAI.NumberTheory.ShaFiniteness.Activation.SceneV
