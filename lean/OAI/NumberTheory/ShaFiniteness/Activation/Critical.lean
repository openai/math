module

public import OAI.NumberTheory.ShaFiniteness.Activation.Scene
public import OAI.NumberTheory.ShaFiniteness.Activation.Balance
public import OAI.NumberTheory.ShaFiniteness.FS.MaskDef
public import OAI.NumberTheory.ShaFiniteness.Fee.Nonneg

/-!
# Costs in the critical slot
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.FS

variable {D : Script} [TapeTheory] (S : FS D)

abbrev masks (s : S.menu) := {X | S.Mask s X}

lemma basis_masks (s : S.menu) : IsBasisLattice (S.masks s) where
  bot_mem := Mask.bot
  top_mem := Mask.top
  infClosed _ h _ k := Mask.inf h k
  supClosed _ h _ k := Mask.sup h k

end OAI.NumberTheory.ShaFiniteness.FS

namespace OAI.NumberTheory.ShaFiniteness.Activation.Scene

open OAI.NumberTheory.RankCircuits EC Param Stage OAI.NumberTheory.HeckeWeil.AR

variable [TapeTheory] [FlagTheory.{1}]
variable {E : Geo} {u : Param} {d : ActData E u} (c : Scene d)

abbrev critical := c.P.can (actSlot c.q).width

lemma funded : c.critical.Funded := c.S.deg_le_ordinary _

lemma goodCost : GoodCost c.critical.stock c.critical.debt :=
  c.funded.goodCost

end OAI.NumberTheory.ShaFiniteness.Activation.Scene
