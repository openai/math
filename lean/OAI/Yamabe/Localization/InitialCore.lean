module
public import OAI.Yamabe.Localization.HybridGeometry
public import OAI.Yamabe.Monopole.AlmostKahlerValidDef
public import OAI.Yamabe.Localization.CoreChartDef
public import OAI.Yamabe.TorusCap.DiskBundle.Coframe
public import OAI.Yamabe.TorusCap.DiskBundle.Space

namespace OAI
/-!
# Initial core model

The original twisted almost-Kähler metric and exceptional cap framing, near the core.
At each point of the core in local physical cap coordinates:

* The standard coframe gives the twisted almost-Kähler presentation, with momentum form
  vanishing at the point.
* The cap coframe pulls back to `rot01(d) ∘ S` (d half the first
  angular coordinate).

This allows an exact holonomy computation in the canonical solution.
-/
set_option autoImplicit false

@[expose] public noncomputable section

namespace Yamabe.Localization.InitialSolution

open Manifolds Monopole TorusCap Holonomy Filter Topology
open scoped Yamabe.NormedInstances

venues X E

/-- Initial twisted almost-Kähler core data. -/
def InitialCore (o : Orientation X) (b : HybridGeometry X) (j : DiskBundle → X)
    (θ : Solder DiskBundle E4) : Prop :=
  ∃ M : TangentialFrame, ∃ α : Form E4 ℝ 1, ∀ w : E4, (channels w).1 = 0 →
    let f := j ∘ coreMap M
    SmoothAt ⊤ f w ∧ (diff f w).IsInvertible ∧
    TwistedAlmostKahler.Presents (o.pull f) (b.pull f).g (b.pull f).kahlerData (fun _ => .id ℝ E4) α w ∧
    α w = 0 ∧
    ∀ᶠ y in 𝓝 w, ∀ v : E4, θ.pull (coreMap M) y v =
      rot01 (M.symm (channels y).2).1 (E4.mk (-v 0) (v 2) (v 1) (v 3))

end Yamabe.Localization.InitialSolution

end

end OAI
