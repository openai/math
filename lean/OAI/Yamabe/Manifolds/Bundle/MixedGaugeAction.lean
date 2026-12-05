module

public import OAI.Yamabe.Manifolds.Bundle.MixedConfigs
public import OAI.Yamabe.Manifolds.Bundle.MixedMaps
public import OAI.Yamabe.Monopole.Pullback
public import OAI.Yamabe.Sobolev.Domain
import OAI.Yamabe.Sobolev.MixedComposition
import OAI.Yamabe.Manifolds.Bundle.SobolevConnections
import OAI.Yamabe.Sobolev.GaugeAction
import OAI.Yamabe.Manifolds.Bundle.SobolevMaps
import OAI.Yamabe.Manifolds.Bundle.SobolevFamilies
import OAI.Yamabe.Sobolev.MixedTrace
import OAI.Yamabe.Manifolds.Bundle.Projections

namespace OAI

/-!
# Functoriality of mixed configurations

Preservation of mixed regularity by the affine action depends on the
connection result; the associated linear representations use only
vector bundle calculus (including composition of bundle maps).

Pullback under submersions also follows immediately from connection and
vector bundle results.
-/

public section
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe
open Manifolds Sobolev Monopole
open Set Filter Topology

sobModels X E
variable
  {Z : Type} [TopologicalSpace Z] [Space Z]
  {B : Bundle X SpinGaugeGroup} {n : ℕ∞} {m : ℕ} [HighOrder m]
  {c c' : Z → Configuration X} {c₀ : Configuration X}
  {s : Set Z} {z : Z} {x : X}

namespace Manifolds.Bundle

include E
variable {B' : Bundle X SpinGaugeGroup} {u : Z → X → SpinGaugeGroup}

/-- Mixed regularity under gauge action. -/
theorem MixedConfigWithin.act (h : B.MixedConfigWithin n m c s z x)
    (hB : B.RegularAt ⊤ x) (hB' : B'.RegularAt ⊤ x)
    (hu : B.MixedMapWithin B' n (m+1) u s z x) :
    B'.MixedConfigWithin n m (fun w => B.act B' (u w) (c w)) s z x :=
  ⟨h.1.gauge hB.adjointGaugeBundle hB'.adjointGaugeBundle (hu.push SpinGaugeGroup.adj),
    (hu.lower (Nat.le_succ m)).act_push SpinGaugeGroup.pos h.2⟩

theorem MixedSectionWithin.linAct (h : B.configDifferences.MixedSectionWithin n m c s z x)
    (hu : B.MixedMapWithin B' n m u s z x) :
    B'.configDifferences.MixedSectionWithin n m (fun w => Configuration.linAct (u w) (c w)) s z x := by
  have hA : ((tangentBundle X).hom B.gaugeAlgebraBundle).MixedSectionWithin n m (fun w => (c w).A) s z x := h.fst
  have hv : B.positiveSpinors.MixedSectionWithin n m (fun w => (c w).v) s z x := h.snd
  exact (((hu.push SpinGaugeGroup.adGauge).mixedSectionWithin).clm_comp hA).prodMk
    (hu.act_push SpinGaugeGroup.pos hv)

theorem MixedSectionWithin.output_act {d : Z → Output X}
    (h : B.equationTarget.MixedSectionWithin n m d s z x) (hu : B.MixedMapWithin B' n m u s z x) :
    B'.equationTarget.MixedSectionWithin n m (fun w => Output.act (u w) (d w)) s z x :=
  hu.act_push SpinGaugeGroup.out h

sobModels Y F

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] in
theorem MixedConfigWithin.pull {f : Y → X} {y : Y}
    (h : B.MixedConfigWithin n m c s z (f y)) (hB : B.RegularAt ⊤ (f y))
    (hf : SmoothAt ⊤ f y) (hd : Function.Surjective (diff f y)) :
    (B.pull f).MixedConfigWithin n m (fun w => Configuration.pull f (c w)) s z y :=
  ⟨h.1.pull hB.adjointGaugeBundle hf hd, h.2.pull hf hd⟩

end Manifolds.Bundle
end Yamabe

end
end OAI
