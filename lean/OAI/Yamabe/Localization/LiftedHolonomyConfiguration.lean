module

public import OAI.Yamabe.NormedInstances.Basic
public import OAI.Yamabe.Localization.LiftedHolonomy
public import OAI.Yamabe.Localization.HolonomyConfiguration
import OAI.Yamabe.Localization.ParallelTransportFamily

namespace OAI

noncomputable section

set_option maxSynthPendingDepth 8

public section

/-! # Lifted gauge holonomy of configurations -/

namespace Yamabe.Localization.Holonomy
open scoped Yamabe.NormedInstances
open Manifolds Monopole
open Set

open Transport

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [RegularModel X ⊤] [FiniteDimensional ℝ E]
variable {z : Configuration X} {s : Set X} {γ : ℝ → X} {n : ℕ∞}

omit [FiniteDimensional ℝ E] in
/-- Gauge transformation law for combined bundle action, using any
path lift of its adjoint projection. -/
theorem liftedHolonomy_actW
    (hs : UniqueDiffOnLeaves s) (hz : (1 : Bundle X SpinGaugeGroup).SmoothConfigOn 0 z s)
    (hγ : SmoothOn 1 γ (Icc 0 1)) (hm : MapsTo γ (Icc 0 1) s)
    {k : X → SpinGaugeGroup} (hk : SmoothOn 1 k s)
    {g : ℝ → UniversalGaugeCover} (hg : ContinuousOn g (Icc 0 1))
    (hp : ∀ t ∈ Icc (0:ℝ) 1, AdjointGaugeGroup.proj (UniversalGaugeCover.toGaugeGroup (g t)) = SpinGaugeGroup.adj (k (γ t))) :
    liftedHolonomy ((1 : Bundle X SpinGaugeGroup).actWithin 1 k z s).A γ = g 1 * liftedHolonomy z.A γ * (g 0)⁻¹ := by
  rw [A_actW]
  exact liftedHolonomy_gaugeW hs (co_of_xo hz) hγ hm
    ((SpinGaugeGroup.adj.smooth.of_le le_top).comp_smoothOn hk) hg hp

omit [FiniteDimensional ℝ E] in
theorem liftedHolonomy_act
    (hz : (1 : Bundle X SpinGaugeGroup).SmoothConfig 0 z) (hγ : SmoothOn 1 γ (Icc 0 1))
    {k : X → SpinGaugeGroup} (hk : Smooth 1 k)
    {g : ℝ → UniversalGaugeCover} (hg : ContinuousOn g (Icc 0 1))
    (hp : ∀ t ∈ Icc (0:ℝ) 1, AdjointGaugeGroup.proj (UniversalGaugeCover.toGaugeGroup (g t)) = SpinGaugeGroup.adj (k (γ t))) :
    liftedHolonomy ((1 : Bundle X SpinGaugeGroup).act 1 k z).A γ = g 1 * liftedHolonomy z.A γ * (g 0)⁻¹ :=
  liftedHolonomy_actW uniqueDiffOnLeaves_univ (fun x _ => hz x) hγ (mapsTo_univ ..) hk.smoothOn hg hp

omit [FiniteDimensional ℝ E] in
/-- Vertical gauge law with winding, for loops. -/
theorem liftedHolonomy_verticalOn
    (hs : UniqueDiffOnLeaves s) (hz : (1 : Bundle X SpinGaugeGroup).SmoothConfigOn 0 z s)
    (hγ : SmoothOn 1 γ (Icc 0 1)) (hm : MapsTo γ (Icc 0 1) s)
    (hloop : γ 1 = γ 0) {k : X → SpinGaugeGroup} (hk : (1 : Bundle X SpinGaugeGroup).GaugeOn 1 1 k s)
    {b : UniversalGaugeCover} (hb : UniversalGaugeCover.toGaugeGroup b = SpinGaugeGroup.vert (k (γ 0))) :
    liftedHolonomy ((1 : Bundle X SpinGaugeGroup).actWithin 1 k z s).A γ =
      UniversalGaugeCover.wind (fun t => SpinGaugeGroup.vert (k (γ t))) * (b * liftedHolonomy z.A γ * b⁻¹) := by
  obtain ⟨hk',hg,hp⟩ := vert_path hγ hm hk
  rw [A_actW]
  exact liftedHolonomy_gaugeW_loop hs (co_of_xo hz) hγ hm
    ((SpinGaugeGroup.adj.smooth.of_le le_top).comp_smoothOn hk') hg hp (by rw [hloop]) hb

omit [FiniteDimensional ℝ E] in
theorem liftedHolonomy_vertical
    (hz : (1 : Bundle X SpinGaugeGroup).SmoothConfig 0 z) (hγ : SmoothOn 1 γ (Icc 0 1))
    (hloop : γ 1 = γ 0) {k : X → SpinGaugeGroup} (hk : (1 : Bundle X SpinGaugeGroup).Gauge 1 1 k)
    {b : UniversalGaugeCover} (hb : UniversalGaugeCover.toGaugeGroup b = SpinGaugeGroup.vert (k (γ 0))) :
    liftedHolonomy ((1 : Bundle X SpinGaugeGroup).act 1 k z).A γ =
      UniversalGaugeCover.wind (fun t => SpinGaugeGroup.vert (k (γ t))) * (b * liftedHolonomy z.A γ * b⁻¹) :=
  liftedHolonomy_verticalOn uniqueDiffOnLeaves_univ (fun x _ => hz x) hγ (mapsTo_univ ..) hloop
    ⟨fun x _ => hk.1 x, fun x _ => hk.2 x⟩ hb

variable {T : Type} [TopologicalSpace T] [Space T] {t : T}

omit [FiniteDimensional ℝ E] in
theorem continuousAt_liftedHolonomy_family
    {A : T → X → TangentFiber X →L[ℝ] GaugeAlgebra} (h : ∀ x, (1 : Bundle X AdjointGaugeGroup).ConnectionFamilyAt 0 A t x)
    {γ : T → ℝ → X} (hγ : SmoothOn 1 (Function.uncurry γ) (univ ×ˢ Icc 0 1)) :
    ContinuousAt (fun p => liftedHolonomy (A p) (γ p)) t :=
  continuousAt_pt (G := UniversalGaugeCover) (A := A)
    (fun x => va_of_cFamA (G := AdjointGaugeGroup) (A := A) (h x)) hγ

omit [FiniteDimensional ℝ E] in
theorem continuousAt_liftedHolonomy_config
    {c : T → Configuration X} (h : ∀ x, (1 : Bundle X SpinGaugeGroup).ConfigFamilyAt 0 c t x)
    {γ : T → ℝ → X} (hγ : SmoothOn 1 (Function.uncurry γ) (univ ×ˢ Icc 0 1)) :
    ContinuousAt (fun p => liftedHolonomy (c p).A (γ p)) t :=
  continuousAt_liftedHolonomy_family (cFam_of_xFam h) hγ

omit [FiniteDimensional ℝ E] in
/-- A continuous family of configurations induces a continuous family of holonomies. -/
theorem continuousAt_liftedHolonomy
    {c : T → Configuration X} (h : ∀ x, (1 : Bundle X SpinGaugeGroup).ConfigFamilyAt 0 c t x)
    (hγ : SmoothOn 1 γ (Icc 0 1)) :
    ContinuousAt (fun p => liftedHolonomy (c p).A γ) t :=
  continuousAt_liftedHolonomy_config h (γ := fun _ => γ)
    (hγ.comp smoothOn_snd (fun _ hx => hx.2))

end Yamabe.Localization.Holonomy

end
end
end OAI
