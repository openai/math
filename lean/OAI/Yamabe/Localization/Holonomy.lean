module

public import OAI.Yamabe.NormedInstances.Basic
public import OAI.Yamabe.Localization.HolonomyDef
import OAI.Yamabe.Localization.ParallelTransport

namespace OAI

noncomputable section

set_option maxSynthPendingDepth 8

public section

/-! # Basic properties of gauge holonomy -/

namespace Yamabe.Localization.Holonomy
open scoped Yamabe.NormedInstances
open Manifolds Monopole
open Set

open Transport

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [RegularModel X ⊤] [FiniteDimensional ℝ E]
variable {Y F : Type} [TopologicalSpace Y] [Space Y] [Model Y F]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [RegularModel Y ⊤] [FiniteDimensional ℝ F]
variable {A : X → TangentFiber X →L[ℝ] GaugeAlgebra} {s : Set X} {γ : ℝ → X}

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] in
/-- For using the gauge group parallel transport API: continuity or other regularity of the connection,
by default stated in adjoint gauge group. -/
theorem co_gau (_hs : UniqueDiffOnLeaves s) (n : ℕ∞) :
    (1 : Bundle X GaugeGroup).SmoothConnectionOn n A s ↔ (1 : Bundle X AdjointGaugeGroup).SmoothConnectionOn n A s := by
  rw [Bundle.smoothConnectionOn_one_iff, Bundle.smoothConnectionOn_one_iff]

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] [RegularModel Y ⊤] [FiniteDimensional ℝ F] in
/-- Holonomy depends only on the raw pulled-back potential.
No regularity needed. -/
theorem holonomy_congr
    {A' : Y → TangentFiber Y →L[ℝ] GaugeAlgebra} {γ' : ℝ → Y}
    (he : ∀ t ∈ Icc (0:ℝ) 1,
      A (γ t) (diffWithin γ (Icc 0 1) t 1) =
      A' (γ' t) (diffWithin γ' (Icc 0 1) t 1)) :
    holonomy A γ = holonomy A' γ' :=
  pt_congr he

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] in
theorem holonomy_eq_of_eqOn (hγ : MapsTo γ (Icc 0 1) s)
    {A' : X → TangentFiber X →L[ℝ] GaugeAlgebra} (he : EqOn A A' s) :
    holonomy A γ = holonomy A' γ :=
  Bundle.parallelTransport_congr (fun _ _ => rfl) (fun _ ht => he (hγ ht))

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] in
/-- A loop (or path) with constant potential along it. -/
theorem holonomy_const (ξ : GaugeAlgebra)
    (hv : ∀ t ∈ Icc (0:ℝ) 1, A (γ t) (diffWithin γ (Icc 0 1) t 1) = ξ) :
    holonomy A γ = Lie.exp GaugeGroup (-ξ) :=
  pt_exp (G := GaugeGroup) ξ hv

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem holonomy_pullW {f : Y → X} {s : Set Y}
    (hs : UniqueDiffOnLeaves s) (hf : SmoothOn 1 f s)
    {γ : ℝ → Y} (hγ : SmoothOn 1 γ (Icc 0 1)) (hm : MapsTo γ (Icc 0 1) s)
    (A : X → TangentFiber X →L[ℝ] GaugeAlgebra) :
    holonomy (Connection.pullWithin f s A) γ = holonomy A (f ∘ γ) :=
  Bundle.parallelTransport_pullWithin (P := 1) hs hf hγ hm

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem holonomy_pull {f : Y → X} (hf : Smooth 1 f)
    {γ : ℝ → Y} (hγ : SmoothOn 1 γ (Icc 0 1)) (A : X → TangentFiber X →L[ℝ] GaugeAlgebra) :
    holonomy (Connection.pull f A) γ = holonomy A (f ∘ γ) :=
  holonomy_pullW uniqueDiffOnLeaves_univ hf.smoothOn hγ (mapsTo_univ ..) A

omit [FiniteDimensional ℝ E] in
/-- Projection to adjoint gauge group transport, e.g. for identifying vertical gauges. -/
theorem proj_holonomy
    (hs : UniqueDiffOnLeaves s) (hA : (1 : Bundle X AdjointGaugeGroup).SmoothConnectionOn 0 A s)
    (hγ : SmoothOn 1 γ (Icc 0 1)) (hm : MapsTo γ (Icc 0 1) s) :
    AdjointGaugeGroup.proj (holonomy A γ) = (1 : Bundle X AdjointGaugeGroup).parallelTransport A γ := by
  have j := ((co_gau hs _).mpr hA).admissiblePath hs Bundle.regularOn_one hγ hm
  refine pt_push AdjointGaugeGroup.proj j ?_
  funext x
  rw [Connection.push_apply, AdjointGaugeGroup.dLie_proj]
  rfl

omit [FiniteDimensional ℝ E] in
/-- Transformation law for a adjoint gauge group gauge admitting a path lift.
Every continuous path admits such a lift, and any works. -/
theorem holonomy_gaugeW
    (hs : UniqueDiffOnLeaves s) (hA : (1 : Bundle X AdjointGaugeGroup).SmoothConnectionOn 0 A s)
    (hγ : SmoothOn 1 γ (Icc 0 1)) (hm : MapsTo γ (Icc 0 1) s)
    {u : X → AdjointGaugeGroup} (hu : SmoothOn 1 u s)
    {g : ℝ → GaugeGroup} (hg : ContinuousOn g (Icc 0 1))
    (hp : ∀ t ∈ Icc (0:ℝ) 1, AdjointGaugeGroup.proj (g t) = u (γ t)) :
    holonomy ((1 : Bundle X AdjointGaugeGroup).gaugeWithin 1 u A s) γ = g 1 * holonomy A γ * (g 0)⁻¹ := by
  refine pt_cover AdjointGaugeGroup.proj AdjointGaugeGroup.proj_cover hs (fun a => a) ?_
    (fun _ => (co_gau hs _).mpr) hA hγ hm hu hg hp
  intro a
  funext x
  rw [Connection.push_apply, AdjointGaugeGroup.dLie_proj]
  rfl

omit [FiniteDimensional ℝ E] in
/-- Power by repeated loop. -/
theorem holonomy_repeat
    (hs : UniqueDiffOnLeaves s) (hA : (1 : Bundle X AdjointGaugeGroup).SmoothConnectionOn 0 A s)
    (hγ : Smooth 1 γ) (hm : ∀ t, γ t ∈ s) (hp : Function.Periodic γ 1) (n : ℤ) :
    holonomy A (fun t => γ ((n:ℝ) * t)) = holonomy A γ ^ n :=
  pt_repeat (((co_gau hs _).mpr hA).admissiblePath hs Bundle.regularOn_one hγ.smoothOn (fun t _ => hm t)) hp n

end Yamabe.Localization.Holonomy

end
end
end OAI
