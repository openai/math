module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.MaskPoly
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.AuxiliaryStabilization
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.PureTargets

/-!
# AuxiliaryCompletion disk interpolation (assembly premise)

Pins the compatible interpolations on auxiliary-stabilized spaces,
in archimedean thermal systems admitting polynomial-scale auxiliary
pads. Use

    [InterpolationSystem] [Mask.Full S]

on `AuxiliaryCompletion (.arch b s p) S`, `Dome (.arch b s p) S`. The interpolation
on AuxiliaryCompletion is the **restriction** of that on stabilized cloud states.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel ThermalPrice Presentation CAT Circuit ShiftedLattice SurfaceEnergy SurfaceEnergy.JetCost

variable {ι : Type} {b : ChargeScale ι}

/-- Arch temperature comparable to step; all polynomial pads allowed. -/
class Mask.Full (S : Mask (Safe b.arch)) : Prop where
  lower : ∃ c : ℝ, ∀ i, b.step i ≤ c * b.t i
  poly : Mask.poly b.arch ≤ S

section
variable [OperatorBounds] [Stabilize.{1,1}] [Window.Supports]
variable (s : ι → Side) (p : ∀ i, Thermal (b.t i)) (S : Mask (Safe b.arch))

structure InterpolationSystem.Layer
    [∀ X, WSpace (AuxiliaryCompletion (.arch b s p) S X)] : Prop where
  disk (X) : DiskSpace (AuxiliaryCompletion (.arch b s p) S X)
  order (X) : WOrder (AuxiliaryCompletion (.arch b s p) S X)
  wet : PreservesInterpolation (AuxiliaryCompletion (.arch b s p) S)
  hosted (X) : Hosted (AuxiliaryCompletion.cell (s := s) (p := p) (S := S) (A := X))

end

class InterpolationSystem : Prop extends OperatorBounds, Stabilize.{1,1}, Window.Supports where
  skyFalls : JetCost.PureTargets.{1}
  skyReady {ι : Type} [OperatorBounds] [Stabilize.{1,1}] [Window.Supports] {b : ChargeScale ι}
    (s : ι → Side) (p : ∀ i, Thermal (b.t i)) (S : Mask (Safe b.arch)) [Mask.Full S] :
    ∃ _ : ∀ X, WSpace (AuxiliaryCompletion (.arch b s p) S X), InterpolationSystem.Layer s p S

variable [InterpolationSystem]

namespace InterpolationSystem
variable (s : ι → Side) (p : ∀ i, Thermal (b.t i))
variable (S : Mask (Safe b.arch)) [Mask.Full S]

instance (X) : WSpace (AuxiliaryCompletion (.arch b s p) S X) :=
  (skyReady s p S).choose X

theorem layer : Layer s p S := (skyReady s p S).choose_spec

instance (X) : DiskSpace (AuxiliaryCompletion (.arch b s p) S X) := (layer s p S).disk X
instance (X) : WOrder (AuxiliaryCompletion (.arch b s p) S X) := (layer s p S).order X
instance : PreservesInterpolation (R := no_index (Safe b.arch)) (AuxiliaryCompletion (.arch b s p) S) :=
  (layer s p S).wet

end InterpolationSystem

variable {s : ι → Side} {p : ∀ i, Thermal (b.t i)}
variable {S T : Mask (Safe b.arch)} [Mask.Full S] [Mask.Full T]
variable {A : Safe b.arch}

namespace AuxiliaryCompletion

lemma hosted : Hosted (cell (s := s) (p := p) (S := S) (A := A)) :=
  (InterpolationSystem.layer s p S).hosted A

lemma ample_cell (x : AuxiliaryCompletion (.arch b s p) S A) : Ample x.cell := hosted.ample x

lemma wMap_cell : WMap (cell (s := s) (p := p) (S := S) (A := A)) := hosted.wMap

instance : PureSpace (AuxiliaryCompletion (.arch b s p) S A) := by
  have := InterpolationSystem.skyFalls
  exact PureTargets.pure hosted

end AuxiliaryCompletion

omit [InterpolationSystem] in
private lemma wider {W : Env ι} {P : ThermalReg W.thermalScale}
    [Sound] [HasCellAction] [Stabilize.{1,1}] [HasInterchange] [Window.Supports]
    {X Y : Type 1} [MetricSpace X] [WSpace X] [MetricSpace Y] [WSpace Y]
    {g : Y → Stable (Cell W) P} (hg : Hosted g)
    {f : X → Y} (hf : Hosted (g ∘ f)) (c : Continuous f) : WMap f where
  continuous := c
  map u v e := by
    let d : C(Circle, Stable (Cell W) P) := ⟨_,hg.isometry.continuous.comp v.continuous⟩
    apply hg.isometry.injective
    rw [hg.wMap.map v d (fun _ => rfl)]
    exact hf.wMap.map u d fun z => congrArg g (e z)

lemma AuxiliaryCompletion.wMap_widen (h : S ≤ T) :
    WMap (widen h (C := .arch b s p) (A := A)) :=
  wider hosted hosted (continuous_widen h)

namespace Dome

lemma hosted : Hosted (fun x : Dome (.arch b s p) S A => AuxiliaryCompletion.cell x.val) where
  ample x := AuxiliaryCompletion.ample_cell x.val
  isometry := AuxiliaryCompletion.isometry_cell.comp CoreState.isometry_val
  wMap := AuxiliaryCompletion.wMap_cell.comp CoreState.wMap_val

instance : PureSpace (Dome (.arch b s p) S A) := by
  have := InterpolationSystem.skyFalls
  exact PureTargets.pure hosted

lemma wMap_widen (h : S ≤ T) :
    WMap (widen h (C := .arch b s p) (A := A)) :=
  wider hosted hosted (continuous_widen h)

end Dome

end OAI.NumberTheory.Transcendence.PeriodBounds
