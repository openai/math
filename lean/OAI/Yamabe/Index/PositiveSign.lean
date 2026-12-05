module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Connected.LocallyPathConnected
public import OAI.Yamabe.Index.SquareCriterion
public import OAI.Yamabe.Manifolds.SmoothBumps
import OAI.Yamabe.Index.FramedExtension
import OAI.Yamabe.Monopole.SpinGaugeAdjoint

namespace OAI

/-!
Provides the framed gauge positivity theorem.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

namespace Yamabe.Index.GaugeSign
open Manifolds Monopole
open scoped Quaternion Yamabe.NormedInstances

public noncomputable section

private lemma fiberAdjointFormula : FiberAdjointFormula := by
  intro s g
  refine ⟨fun i v => ?_, fun v => SpinGaugeGroup.last_adGauge _ _⟩
  change GaugeAlgebra.pr i (SpinGaugeGroup.adGauge (SpinGaugeGroup.proj (s, GaugeGroup.proj g)) v) = _
  rw [SpinGaugeGroup.adGauge_proj]
  change GaugeAlgebra.pr i (GaugeGroup.ad (GaugeGroup.proj g) v) = _
  rw [GaugeGroup.ad_proj, CoveringGaugeGroup.pr_ad]

theorem provide
    {X : Type} [TopologicalSpace X] [Space X] [HasSmoothBumps ⊤ X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [T1Space X] [Nontrivial X]
    {B : Bundle X SpinGaugeGroup} {u : X → SpinGaugeGroup}
    (hfr : ∀ x : X, ∃ f, B.SmoothFrameOn ⊤ f {x}ᶜ)
    (hu : B.Gauge B ⊤ u) (χ : SymbolAutomorphisms B →* ℤˣ) :
    χ (gaugeAutomorphism hu) = 1 := by
  obtain ⟨_, hp⟩ := positive_all hfr (fun _ _ _ => positive_framed fiberAdjointFormula) hu
  exact hp χ

end
end Yamabe.Index.GaugeSign

end OAI
