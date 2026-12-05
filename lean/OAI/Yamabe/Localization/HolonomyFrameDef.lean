module

public import OAI.Yamabe.NormedInstances.Basic
public import OAI.Yamabe.Localization.HolonomyDef
public import OAI.Yamabe.Monopole.Pullback
public import OAI.Yamabe.Manifolds.Riemannian.Metric

namespace OAI

/-!
# Frames for holonomy tests
-/

@[expose] public section

noncomputable section

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Localization.Holonomy
open Manifolds Monopole
open Set

/-- A map into the ambient space, equipped with a trivialization of
the pulled-back combined principal bundle. Raw; smoothness separate. -/
@[ext]
structure FrameTest (X Y : Type) where
  dom : Set Y
  f : Y → X
  /-- Map *to* the trivial bundle. -/
  k : Y → SpinGaugeGroup

namespace FrameTest

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Y F : Type} [TopologicalSpace Y] [Space Y] [Model Y F]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {Z : Type}

def pullW (T : FrameTest X Y) (p : Z → Y) (s : Set Z) : FrameTest X Z :=
  ⟨s, T.f ∘ p, T.k ∘ p⟩

abbrev pull (T : FrameTest X Y) (p : Z → Y) : FrameTest X Z :=
  T.pullW p univ

def reframe (T : FrameTest X Y) (h : Y → SpinGaugeGroup) : FrameTest X Y :=
  ⟨T.dom, T.f, fun y => h y * T.k y⟩

structure Regular (T : FrameTest X Y) (B : Bundle X SpinGaugeGroup) : Prop where
  ud : UniqueDiffOnLeaves T.dom
  so : SmoothOn ⊤ T.f T.dom
  ho : (B.pull T.f).SmoothBundleMapOn 1 ⊤ T.k T.dom

def configuration (T : FrameTest X Y) (B : Bundle X SpinGaugeGroup) (z : Configuration X) :
    Configuration Y :=
  (B.pull T.f).actWithin 1 T.k (Configuration.pullW T.f z T.dom) T.dom

def θ (T : FrameTest X Y) (σ : Solder X E4) : Solder Y E4 :=
  fun y => (SO4.gl (SpinGaugeGroup.rot (T.k y))).toContinuousLinearMap ∘L
    Solder.pullWithin T.f T.dom σ y

abbrev holonomy (T : FrameTest X Y) (B : Bundle X SpinGaugeGroup) (z : Configuration X)
    (γ : ℝ → Y) : GaugeGroup :=
  Holonomy.holonomy (T.configuration B z).A γ

end FrameTest

end Yamabe.Localization.Holonomy

end

end

end OAI
