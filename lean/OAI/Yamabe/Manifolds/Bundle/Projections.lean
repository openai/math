module
public import OAI.Yamabe.Manifolds.Bundle.GaugeIsomorphisms
public import OAI.Yamabe.Monopole.ConfigurationBundles

namespace OAI

/-! # Projection lemmas for bundles associated to a combined structure -/

public section

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Manifolds.Bundle
open Yamabe.Monopole

variable {X Y : Type}

section

@[simp] theorem gaugeAlgebraBundle_one : (1 : Bundle X SpinGaugeGroup).gaugeAlgebraBundle = 1 := push_one SpinGaugeGroup.adGauge

theorem gaugeAlgebraBundle_pull (B : Bundle X SpinGaugeGroup) (f : Y → X) :
    (B.pull f).gaugeAlgebraBundle = B.gaugeAlgebraBundle.pull f := rfl

@[simp] theorem positiveSpinors_one : (1 : Bundle X SpinGaugeGroup).positiveSpinors = 1 := push_one SpinGaugeGroup.pos

theorem positiveSpinors_pull (B : Bundle X SpinGaugeGroup) (f : Y → X) :
    (B.pull f).positiveSpinors = B.positiveSpinors.pull f := rfl

@[simp] theorem negativeSpinors_one : (1 : Bundle X SpinGaugeGroup).negativeSpinors = 1 := push_one SpinGaugeGroup.neg

theorem negativeSpinors_pull (B : Bundle X SpinGaugeGroup) (f : Y → X) :
    (B.pull f).negativeSpinors = B.negativeSpinors.pull f := rfl

@[simp] theorem selfDualForms_one : (1 : Bundle X SpinGaugeGroup).selfDualForms = 1 := push_one SpinGaugeGroup.selfDual

theorem selfDualForms_pull (B : Bundle X SpinGaugeGroup) (f : Y → X) :
    (B.pull f).selfDualForms = B.selfDualForms.pull f := rfl

@[simp] theorem antiSelfDualForms_one : (1 : Bundle X SpinGaugeGroup).antiSelfDualForms = 1 := push_one SpinGaugeGroup.antiSelfDual

theorem antiSelfDualForms_pull (B : Bundle X SpinGaugeGroup) (f : Y → X) :
    (B.pull f).antiSelfDualForms = B.antiSelfDualForms.pull f := rfl

@[simp] theorem equationTarget_one : (1 : Bundle X SpinGaugeGroup).equationTarget = 1 := push_one SpinGaugeGroup.out

theorem equationTarget_pull (B : Bundle X SpinGaugeGroup) (f : Y → X) :
    (B.pull f).equationTarget = B.equationTarget.pull f := rfl

variable [TopologicalSpace X] [Space X]
  {B C : Bundle X SpinGaugeGroup} {n : ℕ∞} {u : X → SpinGaugeGroup} {s : Set X} {x : X}

@[aos]
theorem RegularWithin.gaugeAlgebraBundle (h : B.RegularWithin n s x) :
    B.gaugeAlgebraBundle.RegularWithin n s x :=
  h.push SpinGaugeGroup.adGauge

@[aos]
theorem SmoothBundleMapWithin.gaugeAlgebraBundle (h : B.SmoothBundleMapWithin C n u s x) :
    B.gaugeAlgebraBundle.SmoothBundleMapWithin C.gaugeAlgebraBundle n (SpinGaugeGroup.adGauge ∘ u) s x :=
  h.push SpinGaugeGroup.adGauge

@[aos]
theorem RegularWithin.positiveSpinors (h : B.RegularWithin n s x) :
    B.positiveSpinors.RegularWithin n s x :=
  h.push SpinGaugeGroup.pos

@[aos]
theorem SmoothBundleMapWithin.positiveSpinors (h : B.SmoothBundleMapWithin C n u s x) :
    B.positiveSpinors.SmoothBundleMapWithin C.positiveSpinors n (SpinGaugeGroup.pos ∘ u) s x :=
  h.push SpinGaugeGroup.pos

@[aos]
theorem RegularWithin.negativeSpinors (h : B.RegularWithin n s x) :
    B.negativeSpinors.RegularWithin n s x :=
  h.push SpinGaugeGroup.neg

@[aos]
theorem SmoothBundleMapWithin.negativeSpinors (h : B.SmoothBundleMapWithin C n u s x) :
    B.negativeSpinors.SmoothBundleMapWithin C.negativeSpinors n (SpinGaugeGroup.neg ∘ u) s x :=
  h.push SpinGaugeGroup.neg

@[aos]
theorem RegularWithin.selfDualForms (h : B.RegularWithin n s x) :
    B.selfDualForms.RegularWithin n s x :=
  h.push SpinGaugeGroup.selfDual

@[aos]
theorem SmoothBundleMapWithin.selfDualForms (h : B.SmoothBundleMapWithin C n u s x) :
    B.selfDualForms.SmoothBundleMapWithin C.selfDualForms n (SpinGaugeGroup.selfDual ∘ u) s x :=
  h.push SpinGaugeGroup.selfDual

@[aos]
theorem RegularWithin.antiSelfDualForms (h : B.RegularWithin n s x) :
    B.antiSelfDualForms.RegularWithin n s x :=
  h.push SpinGaugeGroup.antiSelfDual

@[aos]
theorem SmoothBundleMapWithin.antiSelfDualForms (h : B.SmoothBundleMapWithin C n u s x) :
    B.antiSelfDualForms.SmoothBundleMapWithin C.antiSelfDualForms n (SpinGaugeGroup.antiSelfDual ∘ u) s x :=
  h.push SpinGaugeGroup.antiSelfDual

@[aos]
theorem RegularWithin.equationTarget (h : B.RegularWithin n s x) :
    B.equationTarget.RegularWithin n s x :=
  h.push SpinGaugeGroup.out

@[aos]
theorem SmoothBundleMapWithin.equationTarget (h : B.SmoothBundleMapWithin C n u s x) :
    B.equationTarget.SmoothBundleMapWithin C.equationTarget n (SpinGaugeGroup.out ∘ u) s x :=
  h.push SpinGaugeGroup.out

end

end Yamabe.Manifolds.Bundle

end

end OAI
