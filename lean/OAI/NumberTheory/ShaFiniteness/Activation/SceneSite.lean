module

public import OAI.NumberTheory.ShaFiniteness.Activation.Scene
public import OAI.NumberTheory.ShaFiniteness.Ops.Theory
public import OAI.NumberTheory.ShaFiniteness.Tensor.Interface

/-!
# Price site in the scene
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Activation.Scene

open OAI.NumberTheory.RankCircuits EC

variable [TapeTheory] [FlagTheory.{1}] [PriceTheory]
variable {E : Geo} {u : Param} {d : ActData E u} (c : Scene d)

/-- Site at the switching prime. -/
abbrev site := c.S.site d.arena.unram targetMenu

abbrev Tensor := TensorModel c.site

end OAI.NumberTheory.ShaFiniteness.Activation.Scene
