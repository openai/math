module

public import OAI.NumberTheory.ShaAV.SF.Activation.Scene
public import OAI.NumberTheory.ShaFiniteness.Activation.Dawn

/- Modified from ShaFiniteness.Activation.Dawn; see also credits in ShaFiniteness. -/

/-!
# Eye before charge
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits EC
open OAI.NumberTheory.RankCircuits.Square (Stamp)

namespace Activation.SceneV

variable [TapeTheory] [FlagTheory.{1}]
variable {u : ParamV} {d : ActDataV u} (c : SceneV d)

abbrev dawn (w : FinEmb d.K d.arena.p) {t : ℝ} (ht : 0 ≤ t) : c.P.Eye :=
  c.P.dawn c.full ⟨_,w⟩ d.arena.unram ht

end Activation.SceneV
end OAI.NumberTheory.ShaFiniteness
