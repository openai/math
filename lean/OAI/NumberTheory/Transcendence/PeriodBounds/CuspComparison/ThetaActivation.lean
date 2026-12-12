module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ThermalBatch
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.SeedProjection
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Theta
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.LevelThreeCurve

/-! # Thermal activations

Activations without ceremony in the thermal limit. Use `a.ActivatedSeed W.K`
as designation; this slightly abstracts the literal provenance PhaseSeeds
(all literal examples will be proved to blaze). Though it allows any
proxy meter for which the Laws hold, we'll prove uniqueness in order
between *all* such choices. So for a consumer:

* proving a theorem for **all** blazing activations of a ThermalSequence will indeed
  cover the literal ones;
* proving existence results using such witnesses also works if only the
  nodes matter; when needing reference to representatives with literal
  provenance, remember to take witnesses via `PhaseSeeds`, not just
  `ActivatedSeed`.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

variable [Digit]

open CuspComparison LimitStates

/-- Thermal systems admit activations. -/
class CuspComparison.ThetaInputLaws : Prop where
  ignites [Digit] [OriginalSpaceLaws] {α : Type} (W : ThermalSequence α) :
    ∃ a : Activation W.B, a.ActivatedSeed W.K

/-- Theta comparison for thermal activations. -/
class CuspComparison.ThetaConsequence : Prop where
  theta [Digit] [OriginalSpaceLaws] {α : Type} (W : ThermalSequence α)
    {a : Activation W.B} (h : a.ActivatedSeed W.K) (R : SurfaceMetric.LevelThreeModel) :
    a.Theta W.K R.p

namespace ThermalSequence

variable [OriginalSpaceLaws] {α : Type} (W : ThermalSequence α)

lemma ignites [ThetaInputLaws] : ∃ a : Activation W.B, a.ActivatedSeed W.K :=
  ThetaInputLaws.ignites W

lemma theta [ThetaConsequence] {a : Activation W.B} (h : a.ActivatedSeed W.K) (R : SurfaceMetric.LevelThreeModel) :
    a.Theta W.K R.p :=
  ThetaConsequence.theta W h R

variable {β : Type} {V : Ultrafilter β}

abbrev changes (a : Activation W.B) (r : RK W.U V) : Activation (W.pull r).B :=
  a.pull r

lemma kindled {a : Activation W.B} {m}
    (h : a.PhaseSeeds W.K m) (r : RK W.U V) :
    (W.changes a r).PhaseSeeds (W.pull r).K (fun i => m (r.f i)) where
  red t ht := by
    obtain ⟨v,⟨he,c,g⟩,e⟩ := h.red t ht
    exact ⟨fun i => v (r.f i), ⟨fun _ => he _, c, r.tendsto.eventually g⟩,
      funext fun i => congrFun e (r.f i)⟩
  plus t ht := by
    obtain ⟨v,⟨he,c,g⟩,e⟩ := h.plus t ht
    exact ⟨fun i => v (r.f i), ⟨fun _ => he _, c, r.tendsto.eventually g⟩,
      funext fun i => congrFun e (r.f i)⟩

lemma blazes {a : Activation W.B}
    (h : a.ActivatedSeed W.K) (r : RK W.U V) :
    (W.changes a r).ActivatedSeed (W.pull r).K := by
  obtain ⟨_, m, ⟨_,toll,laws⟩, h⟩ := h
  exact ⟨(W.pull r).trace, _, ⟨(W.pull r).grows, toll, fun _ => laws _⟩, W.kindled h r⟩

end ThermalSequence

end OAI.NumberTheory.Transcendence.PeriodBounds
