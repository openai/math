module
public import OAI.Yamabe.NormedInstances.Basic
public import OAI.Yamabe.Monopole.Configurations

namespace OAI

/-! # Pullback and gauge actions on configurations -/

@[expose] public section
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8
noncomputable section

namespace Yamabe
open Manifolds Monopole

variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y : Type} [TopologicalSpace Y] [Space Y]
  {F : Type} [Model Y F] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pull a configuration along a map of bases. Use on the literally pulled bundle. -/
def Monopole.Configuration.pullW (f : X → Y) (z : Configuration Y) (s : Set X) : Configuration X :=
  Configuration.pair (Connection.pullWithin f s z.A) (z.v ∘ f)

abbrev Monopole.Configuration.pull (f : X → Y) (z : Configuration Y) : Configuration X :=
  Configuration.pullW f z Set.univ

/-- Gauge action. k is an iso B→C; for ordinary gauge transformations we take C=B
and require k to fix rotations. -/
def Manifolds.Bundle.actWithin (B C : Bundle X SpinGaugeGroup) (k : X → SpinGaugeGroup)
    (z : Configuration X) (s : Set X) : Configuration X :=
  Configuration.pair
    (B.adjointGaugeBundle.gaugeWithin C.adjointGaugeBundle (SpinGaugeGroup.adj ∘ k) z.A s)
    (fun x => SpinGaugeGroup.pos (k x) (z.v x))

abbrev Manifolds.Bundle.act (B C : Bundle X SpinGaugeGroup) (k : X → SpinGaugeGroup)
    (z : Configuration X) : Configuration X :=
  B.actWithin C k z Set.univ

/-- Fiber action on differences of configurations. -/
def Monopole.SpinGaugeGroup.cfgAct (X : Type) [TopologicalSpace X] [Space X]
    {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : SpinGaugeGroup) : ConfigurationFiber X ≃L[ℝ] ConfigurationFiber X :=
  ((ContinuousLinearEquiv.refl ℝ E).arrowCongr (SpinGaugeGroup.adGauge g)).prodCongr (SpinGaugeGroup.pos g)

/-- Linear part of the gauge action. -/
def Monopole.Configuration.linAct (k : X → SpinGaugeGroup) (z : Configuration X) : Configuration X :=
  fun x => SpinGaugeGroup.cfgAct X (k x) (z x)

/-- Gauge action on outputs. -/
def Monopole.Output.act {X : Type} (k : X → SpinGaugeGroup) (v : Output X) : Output X :=
  fun x => SpinGaugeGroup.out (k x) (v x)

end Yamabe

end

end

end OAI
