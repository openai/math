module

public import OAI.Yamabe.NormedInstances.Basic
public import OAI.Yamabe.Localization.Holonomy
public import OAI.Yamabe.Localization.LiftedHolonomyDef
public import OAI.Yamabe.Monopole.GaugeWinding
import OAI.Yamabe.Localization.ParallelTransport
import Mathlib.Topology.Homotopy.Lifting

namespace OAI

noncomputable section

set_option maxSynthPendingDepth 8

public section

/-! # Lifted gauge holonomy -/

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
/-- For using the universal gauge cover PT API: continuity or other regularity of the connection,
by default stated in adjoint gauge group. -/
theorem co_gauUniv (_hs : UniqueDiffOnLeaves s) (n : ℕ∞) :
    (1 : Bundle X UniversalGaugeCover).SmoothConnectionOn n A s ↔ (1 : Bundle X AdjointGaugeGroup).SmoothConnectionOn n A s := by
  rw [Bundle.smoothConnectionOn_one_iff, Bundle.smoothConnectionOn_one_iff]

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] [RegularModel Y ⊤] [FiniteDimensional ℝ F] in
/-- Holonomy depends only on the raw pulled-back potential.
No regularity needed. -/
theorem liftedHolonomy_congr
    {A' : Y → TangentFiber Y →L[ℝ] GaugeAlgebra} {γ' : ℝ → Y}
    (he : ∀ t ∈ Icc (0:ℝ) 1,
      A (γ t) (diffWithin γ (Icc 0 1) t 1) =
      A' (γ' t) (diffWithin γ' (Icc 0 1) t 1)) :
    liftedHolonomy A γ = liftedHolonomy A' γ' :=
  pt_congr he

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] in
theorem liftedHolonomy_eq_of_eqOn (hγ : MapsTo γ (Icc 0 1) s)
    {A' : X → TangentFiber X →L[ℝ] GaugeAlgebra} (he : EqOn A A' s) :
    liftedHolonomy A γ = liftedHolonomy A' γ :=
  Bundle.parallelTransport_congr (fun _ _ => rfl) (fun _ ht => he (hγ ht))

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] in
/-- A loop (or path) with constant potential along it. -/
theorem liftedHolonomy_const (ξ : GaugeAlgebra)
    (hv : ∀ t ∈ Icc (0:ℝ) 1, A (γ t) (diffWithin γ (Icc 0 1) t 1) = ξ) :
    liftedHolonomy A γ = Lie.exp UniversalGaugeCover (-ξ) :=
  pt_exp (G := UniversalGaugeCover) ξ hv

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem liftedHolonomy_pullW {f : Y → X} {s : Set Y}
    (hs : UniqueDiffOnLeaves s) (hf : SmoothOn 1 f s)
    {γ : ℝ → Y} (hγ : SmoothOn 1 γ (Icc 0 1)) (hm : MapsTo γ (Icc 0 1) s)
    (A : X → TangentFiber X →L[ℝ] GaugeAlgebra) :
    liftedHolonomy (Connection.pullWithin f s A) γ = liftedHolonomy A (f ∘ γ) :=
  Bundle.parallelTransport_pullWithin (P := 1) hs hf hγ hm

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem liftedHolonomy_pull {f : Y → X} (hf : Smooth 1 f)
    {γ : ℝ → Y} (hγ : SmoothOn 1 γ (Icc 0 1)) (A : X → TangentFiber X →L[ℝ] GaugeAlgebra) :
    liftedHolonomy (Connection.pull f A) γ = liftedHolonomy A (f ∘ γ) :=
  liftedHolonomy_pullW uniqueDiffOnLeaves_univ hf.smoothOn hγ (mapsTo_univ ..) A

omit [FiniteDimensional ℝ E] in
/-- Transformation law for a adjoint gauge group gauge admitting a path lift.
Every continuous path admits such a lift, and any works. -/
theorem liftedHolonomy_gaugeW
    (hs : UniqueDiffOnLeaves s) (hA : (1 : Bundle X AdjointGaugeGroup).SmoothConnectionOn 0 A s)
    (hγ : SmoothOn 1 γ (Icc 0 1)) (hm : MapsTo γ (Icc 0 1) s)
    {u : X → AdjointGaugeGroup} (hu : SmoothOn 1 u s)
    {g : ℝ → UniversalGaugeCover} (hg : ContinuousOn g (Icc 0 1))
    (hp : ∀ t ∈ Icc (0:ℝ) 1, AdjointGaugeGroup.proj (UniversalGaugeCover.toGaugeGroup (g t)) = u (γ t)) :
    liftedHolonomy ((1 : Bundle X AdjointGaugeGroup).gaugeWithin 1 u A s) γ = g 1 * liftedHolonomy A γ * (g 0)⁻¹ := by
  refine pt_cover _ (AdjointGaugeGroup.proj_isCover.comp UniversalGaugeCover.cover).isCoveringMap hs (fun a => a) ?_
    (fun _ => (co_gauUniv hs _).mpr) hA hγ hm hu hg hp
  intro a
  funext x
  rw [Connection.push_apply, SmoothGroupHom.dLie_comp, AdjointGaugeGroup.dLie_proj, UniversalGaugeCover.dLie_toGau]
  rfl

omit [FiniteDimensional ℝ E] in
/-- Power by repeated loop. -/
theorem liftedHolonomy_repeat
    (hs : UniqueDiffOnLeaves s) (hA : (1 : Bundle X AdjointGaugeGroup).SmoothConnectionOn 0 A s)
    (hγ : Smooth 1 γ) (hm : ∀ t, γ t ∈ s) (hp : Function.Periodic γ 1) (n : ℤ) :
    liftedHolonomy A (fun t => γ ((n:ℝ) * t)) = liftedHolonomy A γ ^ n :=
  pt_repeat (((co_gauUniv hs _).mpr hA).admissiblePath hs Bundle.regularOn_one hγ.smoothOn (fun t _ => hm t)) hp n

omit [FiniteDimensional ℝ E] in
/-- Projection of lifted holonomy. -/
theorem proj_liftedHolonomy
    (hs : UniqueDiffOnLeaves s) (hA : (1 : Bundle X AdjointGaugeGroup).SmoothConnectionOn 0 A s)
    (hγ : SmoothOn 1 γ (Icc 0 1)) (hm : MapsTo γ (Icc 0 1) s) :
    UniversalGaugeCover.toGaugeGroup (liftedHolonomy A γ) = holonomy A γ := by
  have j := ((co_gauUniv hs _).mpr hA).admissiblePath hs Bundle.regularOn_one hγ hm
  refine pt_push UniversalGaugeCover.toGaugeGroup j ?_
  funext x
  rw [Connection.push_apply, UniversalGaugeCover.dLie_toGau]
  rfl

omit [FiniteDimensional ℝ E] in
/-- The gauge transformation law with winding.
Here `g` is any closed gauge group-lift of the given gauge along the loop;
`b` is any universal-cover lift of `g` at the basepoint. -/
theorem liftedHolonomy_gaugeW_loop
    (hs : UniqueDiffOnLeaves s) (hA : (1 : Bundle X AdjointGaugeGroup).SmoothConnectionOn 0 A s)
    (hγ : SmoothOn 1 γ (Icc 0 1)) (hm : MapsTo γ (Icc 0 1) s)
    {u : X → AdjointGaugeGroup} (hu : SmoothOn 1 u s)
    {g : ℝ → GaugeGroup} (hg : ContinuousOn g (Icc 0 1))
    (hp : ∀ t ∈ Icc (0:ℝ) 1, AdjointGaugeGroup.proj (g t) = u (γ t))
    (hg1 : g 1 = g 0)
    {b : UniversalGaugeCover} (hb : UniversalGaugeCover.toGaugeGroup b = g 0) :
    liftedHolonomy ((1 : Bundle X AdjointGaugeGroup).gaugeWithin 1 u A s) γ =
      UniversalGaugeCover.wind (fun t => g t) * (b * liftedHolonomy A γ * b⁻¹) := by
  have cg := continuousOn_iff_continuous_domRestrict.mp hg
  obtain ⟨d,hd,e⟩ := UniversalGaugeCover.cover0.covering.exists_path_lifts ⟨_,cg⟩ b hb.symm
  have w : UniversalGaugeCover.wind (fun t => g t) = (d 0)⁻¹ * d 1 :=
    UniversalGaugeCover.cover0.wind_of_lift d.continuous (congrFun hd)
  have c : Commute (UniversalGaugeCover.wind (fun t => g t)) b :=
    UniversalGaugeCover.cover0.ker_central (UniversalGaugeCover.cover0.proj_wind_loop cg hg1.symm) b
  let f := d ∘ Set.projIcc (0 : ℝ) 1 zero_le_one
  have hf : Continuous f := d.continuous.comp continuous_projIcc
  have ef t (ht : t ∈ Icc (0:ℝ) 1) : f t = d ⟨t,ht⟩ := by
    simp [f, projIcc_of_mem _ ht]
  have hpf t (ht : t ∈ Icc (0:ℝ) 1) : AdjointGaugeGroup.proj (UniversalGaugeCover.toGaugeGroup (f t)) = u (γ t) := by
    rw [ef t ht, ← hp t ht]
    exact congrArg AdjointGaugeGroup.proj (congrFun hd ⟨t,ht⟩)
  rw [liftedHolonomy_gaugeW hs hA hγ hm hu hf.continuousOn hpf, ef 0 zero01, ef 1 one01,
      ← mul_assoc, ← mul_assoc, c.eq, w, ← e]
  rw [mul_inv_cancel_left]
  rfl

end Yamabe.Localization.Holonomy

end
end
end OAI
