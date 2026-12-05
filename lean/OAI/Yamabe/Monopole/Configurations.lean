module
public import OAI.Yamabe.Monopole.ConfigurationBundles
public import OAI.Yamabe.Manifolds.Bundle.Connection
public import Mathlib.Analysis.Normed.Operator.Prod

namespace OAI

/-! # Configurations

On a combined structure a configuration consists of

* a gauge connection (represented on the `AdjointGaugeGroup` bundle),
* a positive spinor.

The gauge connection combines with any connection on the `SO4`
bundle to give a connection on the combined structure.
-/

@[expose] public section
noncomputable section

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Monopole
open Yamabe.Manifolds

variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Combined connection. -/
def joinConn (α : Connection X SO4) (A : Connection X AdjointGaugeGroup) :
    Connection X SpinGaugeGroup :=
  fun x => (α x).prod (A x)

theorem joinConn_apply (α : Connection X SO4) (A : Connection X AdjointGaugeGroup) (x : X) :
    joinConn α A x = (α x).prod (A x) := rfl

end Yamabe.Monopole

namespace Yamabe.Manifolds.Bundle
open Yamabe.Monopole

theorem gaugeAlgebraBundle_eq_ad {X : Type} (B : Bundle X SpinGaugeGroup) :
    B.gaugeAlgebraBundle = B.adjointGaugeBundle.ad := rfl

variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Configuration regularity within at a point. -/
def SmoothConfigWithin (B : Bundle X SpinGaugeGroup) (n : ℕ∞) (z : Configuration X) (s : Set X)
    (x : X) : Prop :=
  B.adjointGaugeBundle.SmoothConnectionWithin n z.A s x ∧ B.positiveSpinors.SmoothSectionWithin n z.v s x

def SmoothConfigAt (B : Bundle X SpinGaugeGroup) (n : ℕ∞) (z : Configuration X) (x : X) : Prop :=
  B.SmoothConfigWithin n z Set.univ x

def SmoothConfigOn (B : Bundle X SpinGaugeGroup) (n : ℕ∞) (z : Configuration X) (s : Set X) : Prop :=
  ∀ x ∈ s, B.SmoothConfigWithin n z s x

def SmoothConfig (B : Bundle X SpinGaugeGroup) (n : ℕ∞) (z : Configuration X) : Prop :=
  ∀ x, B.SmoothConfigAt n z x

attribute [jet_goal z] SmoothConfigWithin
attribute [jet_abbrev] SmoothConfigAt SmoothConfigOn SmoothConfig

variable {B : Bundle X SpinGaugeGroup} {n : ℕ∞} {z : Configuration X} {s : Set X} {x : X}

theorem SmoothConfigWithin.A (h : B.SmoothConfigWithin n z s x) :
    B.adjointGaugeBundle.SmoothConnectionWithin n z.A s x :=
  h.1

theorem SmoothConfigWithin.v (h : B.SmoothConfigWithin n z s x) :
    B.positiveSpinors.SmoothSectionWithin n z.v s x :=
  h.2

theorem SmoothConfigWithin.mk
    (hA : B.adjointGaugeBundle.SmoothConnectionWithin n z.A s x)
    (hv : B.positiveSpinors.SmoothSectionWithin n z.v s x) :
    B.SmoothConfigWithin n z s x :=
  ⟨hA, hv⟩

theorem SmoothConfigAt.A (h : B.SmoothConfigAt n z x) :
    B.adjointGaugeBundle.SmoothConnectionAt n z.A x :=
  h.1

theorem SmoothConfigAt.v (h : B.SmoothConfigAt n z x) :
    B.positiveSpinors.SmoothSectionAt n z.v x :=
  h.2

theorem SmoothConfigAt.mk
    (hA : B.adjointGaugeBundle.SmoothConnectionAt n z.A x)
    (hv : B.positiveSpinors.SmoothSectionAt n z.v x) :
    B.SmoothConfigAt n z x :=
  ⟨hA, hv⟩

theorem SmoothConfigOn.A (h : B.SmoothConfigOn n z s) :
    B.adjointGaugeBundle.SmoothConnectionOn n z.A s :=
  fun x hx => (h x hx).1

theorem SmoothConfigOn.v (h : B.SmoothConfigOn n z s) :
    B.positiveSpinors.SmoothSectionOn n z.v s :=
  fun x hx => (h x hx).2

theorem SmoothConfigOn.mk
    (hA : B.adjointGaugeBundle.SmoothConnectionOn n z.A s)
    (hv : B.positiveSpinors.SmoothSectionOn n z.v s) :
    B.SmoothConfigOn n z s :=
  fun x hx => ⟨hA x hx, hv x hx⟩

theorem SmoothConfig.A (h : B.SmoothConfig n z) :
    B.adjointGaugeBundle.SmoothConnection n z.A :=
  fun x => (h x).1

theorem SmoothConfig.v (h : B.SmoothConfig n z) :
    B.positiveSpinors.SmoothSection n z.v :=
  fun x => (h x).2

theorem SmoothConfig.mk
    (hA : B.adjointGaugeBundle.SmoothConnection n z.A)
    (hv : B.positiveSpinors.SmoothSection n z.v) :
    B.SmoothConfig n z :=
  fun x => ⟨hA x, hv x⟩

end Yamabe.Manifolds.Bundle

end

end

end OAI
