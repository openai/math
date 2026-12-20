module

public import OAI.NumberTheory.ShaAV.SF.Activation.Scene
public import OAI.NumberTheory.ShaFiniteness.Activation.Route

/- Modified from ShaFiniteness.Activation.Pulse; see also credits in ShaFiniteness. -/

/-!
# Properties of the seed used in shifts through the charged reading
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Activation.SceneV

open OAI.NumberTheory.RankCircuits EC OAI.NumberTheory.HeckeWeil.AR

variable [TapeTheory] [FlagTheory.{1}]
variable {u : ParamV} {d : ActDataV u} (c : SceneV d)

/-- Slot seed properties for use in the charge shift criterion.

The absorption property uses a *common* reading on all branches (but
allows the amount of each shift to depend on the branch). -/
structure Pulse (Y : c.Flag) : Prop where
  size_sq : size Y ^ 2 ≤ scale c.q
  fixed (g : d.script.Br → Gate) (hg : ∀ σ, (g σ).On c.l.mark.bits) :
    c.P.route g Y = Y
  ortho {x : c.S.State} (hx : c.S.meter.Ch c.l.mark.bits x) :
    pair Y (c.showFlag x) = 0
  absorb (v) (a : d.script.Br → c.α → u.Γ) :
    let H := cadd Y (c.showFlag (c.marker v))
    dist (c.P.route (fun σ => c.l.shift (a σ ∘ c.tag v)) H) H ^ 2 ≤
      scale c.q / u.L ^ (0.2:ℝ)

/-- Route for a reading-dependent shift, where the reading now varies
with branch, matching the charge at each vertical place. -/
def ripple (w) (a : d.script.Br → c.α → u.Γ) (σ : d.script.Br) :=
  c.l.shift (a σ ∘ c.key w σ)

end OAI.NumberTheory.ShaFiniteness.Activation.SceneV
