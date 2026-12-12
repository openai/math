module

public import OAI.Yamabe.TorusCap.BoundaryHolonomyConnection
public import OAI.Yamabe.TorusCap.BoundaryHolonomyLoop
public import OAI.Yamabe.Manifolds.TorusCharts
public import OAI.Yamabe.Localization.HolonomyDef

/-!
Holonomy conditions for continuous tangential connections along loops in the seam torus.
-/

namespace OAI

set_option maxSynthPendingDepth 8

@[expose] public noncomputable section

namespace Yamabe.TorusCap

open Manifolds Monopole
open scoped Yamabe.NormedInstances

/-- Straight loop holonomy of slice connection. -/
def sliceHolonomy (u : Tor3 → TangentialFiber) (v : Fin 3 → ℤ) (o : Tor3) : GaugeGroup :=
  Localization.Holonomy.holonomy (sliceConnection u) (yLoop v o)

/-- Both short holonomies are small at some base point. -/
def Sampled (ε : ℝ) (u : Tor3 → TangentialFiber) : Prop :=
  ∃ o : Tor3, ∀ i : Fin 3, i ≠ 0 →
    dist (sliceHolonomy u (Pi.single i 1) o) 1 ≤ ε

lemma Sampled.mono {u : Tor3 → TangentialFiber} {ε ε' : ℝ} (h : Sampled ε u) (le : ε ≤ ε') :
    Sampled ε' u := by
  obtain ⟨o, ho⟩ := h
  exact ⟨o, fun i hi => (ho i hi).trans le⟩

/-- Meridian holonomy is the distinguished central sign (spin disk framing). -/
def MeridionalHolonomy (p j : ℤ) (u : Tor3 → TangentialFiber) : Prop :=
  sliceHolonomy u ![p, -1, j] 0 = GaugeGroup.z

end Yamabe.TorusCap

end

end OAI
