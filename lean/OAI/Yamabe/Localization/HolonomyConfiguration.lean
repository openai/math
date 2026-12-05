module

public import OAI.Yamabe.NormedInstances.Basic
public import OAI.Yamabe.Localization.Holonomy
public import OAI.Yamabe.Monopole.Pullback
public import OAI.Yamabe.Manifolds.Bundle.ConfigFamilies
import OAI.Yamabe.Localization.ParallelTransportFamily

namespace OAI

noncomputable section

set_option maxSynthPendingDepth 8

public section

/-! # Gauge holonomy of configurations -/

namespace Yamabe.Localization.Holonomy
open scoped Yamabe.NormedInstances
open Manifolds Monopole
open Set

open Transport

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [RegularModel X ⊤] [FiniteDimensional ℝ E]
variable {z : Configuration X} {s : Set X} {γ : ℝ → X} {n : ℕ∞}

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] in
/-- Rewrites away the adjoint bundle of the trivial combined spin and gauge group bundle. -/
theorem co_of_xo (hz : (1 : Bundle X SpinGaugeGroup).SmoothConfigOn n z s) :
    (1 : Bundle X AdjointGaugeGroup).SmoothConnectionOn n z.A s := by
  rw [← Bundle.adjointGaugeBundle_one]
  exact hz.A

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] in
theorem co_of_xSm (hz : (1 : Bundle X SpinGaugeGroup).SmoothConfig n z) :
    (1 : Bundle X AdjointGaugeGroup).SmoothConnectionOn n z.A univ :=
  co_of_xo (fun x _ => hz x)

omit [FiniteDimensional ℝ E] in
/-- Gauge transformation law for combined bundle action, using any
path lift of its adjoint projection. -/
theorem holonomy_actW
    (hs : UniqueDiffOnLeaves s) (hz : (1 : Bundle X SpinGaugeGroup).SmoothConfigOn 0 z s)
    (hγ : SmoothOn 1 γ (Icc 0 1)) (hm : MapsTo γ (Icc 0 1) s)
    {k : X → SpinGaugeGroup} (hk : SmoothOn 1 k s)
    {g : ℝ → GaugeGroup} (hg : ContinuousOn g (Icc 0 1))
    (hp : ∀ t ∈ Icc (0:ℝ) 1, AdjointGaugeGroup.proj (g t) = SpinGaugeGroup.adj (k (γ t))) :
    holonomy ((1 : Bundle X SpinGaugeGroup).actWithin 1 k z s).A γ = g 1 * holonomy z.A γ * (g 0)⁻¹ := by
  rw [A_actW]
  exact holonomy_gaugeW hs (co_of_xo hz) hγ hm
    ((SpinGaugeGroup.adj.smooth.of_le le_top).comp_smoothOn hk) hg hp

omit [FiniteDimensional ℝ E] in
theorem holonomy_act
    (hz : (1 : Bundle X SpinGaugeGroup).SmoothConfig 0 z) (hγ : SmoothOn 1 γ (Icc 0 1))
    {k : X → SpinGaugeGroup} (hk : Smooth 1 k)
    {g : ℝ → GaugeGroup} (hg : ContinuousOn g (Icc 0 1))
    (hp : ∀ t ∈ Icc (0:ℝ) 1, AdjointGaugeGroup.proj (g t) = SpinGaugeGroup.adj (k (γ t))) :
    holonomy ((1 : Bundle X SpinGaugeGroup).act 1 k z).A γ = g 1 * holonomy z.A γ * (g 0)⁻¹ :=
  holonomy_actW uniqueDiffOnLeaves_univ (fun x _ => hz x) hγ (mapsTo_univ ..) hk.smoothOn hg hp

omit [FiniteDimensional ℝ E] in
/-- For a vertical gauge there is a preferred lift. -/
theorem holonomy_verticalOn
    (hs : UniqueDiffOnLeaves s) (hz : (1 : Bundle X SpinGaugeGroup).SmoothConfigOn 0 z s)
    (hγ : SmoothOn 1 γ (Icc 0 1)) (hm : MapsTo γ (Icc 0 1) s)
    {k : X → SpinGaugeGroup} (hk : (1 : Bundle X SpinGaugeGroup).GaugeOn 1 1 k s) :
    holonomy ((1 : Bundle X SpinGaugeGroup).actWithin 1 k z s).A γ =
      SpinGaugeGroup.vert (k (γ 1)) * holonomy z.A γ * (SpinGaugeGroup.vert (k (γ 0)))⁻¹ := by
  obtain ⟨hk',hg,hp⟩ := vert_path hγ hm hk
  exact holonomy_actW hs hz hγ hm hk' hg hp

omit [FiniteDimensional ℝ E] in
theorem holonomy_vertical
    (hz : (1 : Bundle X SpinGaugeGroup).SmoothConfig 0 z) (hγ : SmoothOn 1 γ (Icc 0 1))
    {k : X → SpinGaugeGroup} (hk : (1 : Bundle X SpinGaugeGroup).Gauge 1 1 k) :
    holonomy ((1 : Bundle X SpinGaugeGroup).act 1 k z).A γ =
      SpinGaugeGroup.vert (k (γ 1)) * holonomy z.A γ * (SpinGaugeGroup.vert (k (γ 0)))⁻¹ :=
  holonomy_verticalOn uniqueDiffOnLeaves_univ (fun x _ => hz x) hγ (mapsTo_univ ..)
    ⟨fun x _ => hk.1 x, fun x _ => hk.2 x⟩

variable {T : Type} [TopologicalSpace T] [Space T] {t : T}

omit [FiniteDimensional ℝ E] in
theorem continuousAt_holonomy_family
    {A : T → X → TangentFiber X →L[ℝ] GaugeAlgebra} (h : ∀ x, (1 : Bundle X AdjointGaugeGroup).ConnectionFamilyAt 0 A t x)
    {γ : T → ℝ → X} (hγ : SmoothOn 1 (Function.uncurry γ) (univ ×ˢ Icc 0 1)) :
    ContinuousAt (fun p => holonomy (A p) (γ p)) t :=
  continuousAt_pt (G := GaugeGroup) (A := A)
    (fun x => va_of_cFamA (G := AdjointGaugeGroup) (A := A) (h x)) hγ

omit [FiniteDimensional ℝ E] in
theorem continuousAt_holonomy_config
    {c : T → Configuration X} (h : ∀ x, (1 : Bundle X SpinGaugeGroup).ConfigFamilyAt 0 c t x)
    {γ : T → ℝ → X} (hγ : SmoothOn 1 (Function.uncurry γ) (univ ×ˢ Icc 0 1)) :
    ContinuousAt (fun p => holonomy (c p).A (γ p)) t :=
  continuousAt_holonomy_family (cFam_of_xFam h) hγ

omit [FiniteDimensional ℝ E] in
/-- A continuous family of configurations induces a continuous family of holonomies. -/
theorem continuousAt_holonomy
    {c : T → Configuration X} (h : ∀ x, (1 : Bundle X SpinGaugeGroup).ConfigFamilyAt 0 c t x)
    (hγ : SmoothOn 1 γ (Icc 0 1)) :
    ContinuousAt (fun p => holonomy (c p).A γ) t :=
  continuousAt_holonomy_config h (γ := fun _ => γ)
    (hγ.comp smoothOn_snd (fun _ hx => hx.2))

end Yamabe.Localization.Holonomy

end
end
end OAI
