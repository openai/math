module

public import OAI.NumberTheory.ShaAV.SF.Activation.Scene
public import OAI.NumberTheory.ShaFiniteness.Ops.Theory
public import OAI.NumberTheory.ShaFiniteness.Tensor.Interface

/- Modified from ShaFiniteness.Activation.SceneSite; see also credits in ShaFiniteness. -/

/-!
# Price site in the scene
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Activation.SceneV

open OAI.NumberTheory.RankCircuits EC

variable [TapeTheory] [FlagTheory.{1}] [PriceTheory]
variable {u : ParamV} {d : ActDataV u} (c : SceneV d)

/-- Site at the switching prime. -/
abbrev site := c.S.site d.arena.unram targetMenu

abbrev Tensor := TensorModel c.site

end OAI.NumberTheory.ShaFiniteness.Activation.SceneV
