module

public import OAI.NumberTheory.ShaAV.SF.Activation.Screen
public import OAI.NumberTheory.ShaAV.SF.Activation.Pulse

/- Modified from ShaFiniteness.Activation.Quiet; see also credits in ShaFiniteness. -/

/-!
# The through-charge shift theorem
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits EC OAI.NumberTheory.HeckeWeil.AR
open scoped BigOperators

variable [TapeTheory] [FlagTheory.{1}]

namespace Activation.SceneV
variable {u : ParamV} {d : ActDataV u} (c : SceneV d)

/-- Each charge-relative shift has small squared effect on the seed.
Exceptional squared effects are bounded by a term with small mean. -/
def Quiet (Y : c.Flag) : Prop :=
  ∃ ε : FinEmb d.K d.arena.p → ℝ,
    (∀ w, 0 ≤ ε w) ∧
    (𝔼 w, ε w) ≤ scale c.q * u.X ^ 10 ∧
    ∀ w a, dist (c.screen w (c.P.route (c.ripple w a) Y)) (c.screen w Y) ^ 2 ≤
      scale c.q * u.P / u.L ^ (0.1:ℝ) + ε w

end Activation.SceneV

/-- Shift through charge. Requires only the ordinary budget. -/
class PulseTheoryV : Prop where
  quiet {u : ParamV} {d : ActDataV u} {c : Activation.SceneV d}
    (low : (c.P.can (actSlot c.q).width).mass ≤ scale c.q * u.L ^ 4)
    {Y : c.Flag} (seed : c.Pulse Y) : c.Quiet Y

end OAI.NumberTheory.ShaFiniteness
