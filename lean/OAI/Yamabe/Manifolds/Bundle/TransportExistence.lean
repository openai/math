module

public import OAI.Yamabe.Manifolds.Bundle.HorizontalFrames
public import OAI.Yamabe.Manifolds.Velocity.LogDerivativeODE
import OAI.Yamabe.Manifolds.Continue.PathPropagation
import OAI.Yamabe.Manifolds.ProductModel
import OAI.Yamabe.Manifolds.Smooth.LinearMaps
import OAI.Yamabe.Manifolds.SmoothWithin.PartialDerivative
import Mathlib.Tactic.Group

namespace OAI

/-!
# Existence of parallel transport

The main result `AdmissiblePath.exists_horizontal` gives a horizontal frame
over any interval on which the hypotheses hold. We also prepare for
smooth dependence by proving a parameter regularity lemma for the
Lie-algebra-valued coefficients in the local development problem.
-/

public section

noncomputable section
set_option maxSynthPendingDepth 8

open Set Filter Topology
open scoped Yamabe.NormedInstances

namespace Yamabe.Manifolds.Bundle

open Function
open scoped LieCharts

variable {X E : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]

variable {P : Bundle X G} {s : Set X} {I : Set ℝ}

section AdmissiblePaths

variable {γ : ℝ → X} {A : Connection X G}

theorem AdmissiblePath.regular (h : P.AdmissiblePath A γ I) :
    (P.pull γ).RegularOn 1 I := by
  obtain ⟨s,_,hP,_,hm⟩ := h.exists_connection_domain
  exact hP.pull h.smooth_path hm

theorem AdmissiblePath.mono (h : P.AdmissiblePath A γ I) {J : Set ℝ} (hj : J ⊆ I) :
    P.AdmissiblePath A γ J := by
  obtain ⟨s,hs,hP,hA,hm⟩ := h.exists_connection_domain
  exact ⟨h.smooth_path.mono hj,s,hs,hP,hA,fun _ hx => hm (hj hx)⟩

theorem AdmissiblePath.comp (h : P.AdmissiblePath A γ I)
    {r : ℝ → ℝ} {J : Set ℝ} (hr : SmoothOn 1 r J) (hm : MapsTo r J I) :
    P.AdmissiblePath A (γ ∘ r) J := by
  obtain ⟨s,hs,hP,hA,hγ⟩ := h.exists_connection_domain
  exact ⟨h.smooth_path.comp hr hm,s,hs,hP,hA,hγ.comp hm⟩

theorem SmoothConnectionOn.admissiblePath {n : ℕ∞} (hA : P.SmoothConnectionOn n A s)
    (hs : UniqueDiffOnLeaves s) (hP : P.RegularOn 1 s)
    (hγ : SmoothOn 1 γ I) (hm : MapsTo γ I s) :
    P.AdmissiblePath A γ I :=
  ⟨hγ,s,hs,hP,(fun x hx => SmoothWithin.of_le (hA x hx) bot_le),hm⟩

theorem SmoothConnection.admissiblePath [RegularModel X 0] {n : ℕ∞} (hA : P.SmoothConnection n A)
    (hP : P.Regular 1) (hγ : SmoothOn 1 γ I) :
    P.AdmissiblePath A γ I :=
  SmoothConnectionOn.admissiblePath (n := n) (fun x _ => hA x)
    uniqueDiffOnLeaves_univ (fun x _ => hP x) hγ (mapsTo_univ ..)

@[expose] def radialVelocity (P : Bundle X G) (A : Connection X G) (γ : ℝ → X)
    (I : Set ℝ) (x : X) (t : ℝ) : Lie G :=
  (P.pull γ).potentialWithin (P.frame x ∘ γ) (Connection.pullWithin γ I A) I t 1

end AdmissiblePaths

section Family

variable {T : Type*} [TopologicalSpace T] [Space T]
variable {S : Set T} {n : ℕ∞} {A : T → Connection X G} {γ : T → ℝ → X}
  {p : T} {t : ℝ}

/-- A regular family of admissible paths. -/
structure TransportFamily (P : Bundle X G) (n : ℕ∞)
    (A : T → Connection X G) (γ : T → ℝ → X)
    (s : Set X) (S : Set T) (I : Set ℝ) : Prop where
  uniqueDiffOnLeaves : UniqueDiffOnLeaves s
  regular : P.RegularOn (n+1) s
  smooth_potentials : ∀ p ∈ S, ∀ x ∈ s,
    (((tangentBundle X).hom 1).pull Prod.snd).SmoothSectionWithin n
      (fun z => P.potentialWithin (P.frame x) (A z.1) s z.2) (S ×ˢ s) (p,x)
  smooth_paths : SmoothOn (n+1) (uncurry γ) (S ×ˢ I)
  maps : MapsTo (uncurry γ) (S ×ˢ I) s

theorem SmoothConnectionOn.transportFamily_const {A : Connection X G} (hA : P.SmoothConnectionOn n A s)
    (hs : UniqueDiffOnLeaves s) (hP : P.RegularOn (n+1) s)
    (hγ : SmoothOn (n+1) (uncurry γ) (S ×ˢ I))
    (hm : MapsTo (uncurry γ) (S ×ˢ I) s) :
    P.TransportFamily n (fun _ => A) γ s S I := by
  refine ⟨hs,hP,?_,hγ,hm⟩
  intro p hp x hx
  exact SmoothWithin.comp (x := (p,x)) (s := S ×ˢ s) (f := Prod.snd)
    (hA x hx) smoothWithin_snd (fun _ h => h.2)

namespace TransportFamily

variable (h : P.TransportFamily n A γ s S I)
include h

theorem smoothConnectionOn (hp : p ∈ S) : P.SmoothConnectionOn n (A p) s :=
  fun x hx => SmoothWithin.comp (x := x) (s := s) (f := fun y => (p,y))
    (h.smooth_potentials p hp x hx) (smoothWithin_const.prodMk smoothWithin_id) (fun _ hy => ⟨hp,hy⟩)

theorem admissiblePath (hp : p ∈ S) : P.AdmissiblePath (A p) (γ p) I := by
  have hm : MapsTo (γ p) I s := fun t ht => h.maps (x := (p,t)) ⟨hp,ht⟩
  have le : 1 ≤ n + 1 := le_add_self
  have hs : SmoothOn 1 (γ p) I :=
    (h.smooth_paths.of_le le).comp (smoothOn_const.prodMk smoothOn_id) (fun _ ht => ⟨hp,ht⟩)
  exact (h.smoothConnectionOn hp).admissiblePath h.uniqueDiffOnLeaves (h.regular.of_le le) hs hm

theorem eventually_smoothFrameWithin (hp : p ∈ S) (ht : t ∈ I) :
    ∀ᶠ z in 𝓝[S ×ˢ I] (p,t),
      P.SmoothFrameWithin (n+1) (P.frame (γ p t)) s (γ z.1 z.2) := by
  have hw := h.regular _ (h.maps (x := (p,t)) ⟨hp,ht⟩)
  exact ((h.smooth_paths.continuousOn (p,t) ⟨hp,ht⟩).tendsto_nhdsWithin h.maps).eventually
    hw.eventually_frame

theorem maps_slice (hp : p ∈ S) : MapsTo (γ p) I s :=
  fun t ht => h.maps (x := (p,t)) ⟨hp,ht⟩

theorem eventually_smoothFrameWithin_ray (hp : p ∈ S) (ht : t ∈ I) :
    ∀ᶠ z in 𝓝[S ×ˢ I] (p,t),
      (P.pull (γ z.1)).SmoothFrameWithin 1 (P.frame (γ p t) ∘ γ z.1) I z.2 := by
  filter_upwards [h.eventually_smoothFrameWithin hp ht, self_mem_nhdsWithin] with z hz hz'
  exact (hz.of_le le_add_self).pull ((h.admissiblePath hz'.1).smooth_path _ hz'.2) (h.maps_slice hz'.1)

omit h in
private theorem tangentBundle_inv [RegularModel X 1] {x y : X} (hy : y ∈ chartSource x) (w : E) :
    (tangentBundle X).frame x y (diff (coord x) y w) = w := by
  have r : (diff (coord x) y).IsInvertible := ⟨coordDiff x hy, rfl⟩
  simp only [tangentBundle, dite_eq_left r]
  have hm : diff (coord x) y w = r.choose w :=
    DFunLike.congr_fun r.choose_spec.symm w
  rw [hm]
  exact r.choose.symm_apply_apply w

theorem smoothWithin_radialVelocity [RegularModel X 1] [RegularModel X (n+1)]
    (hu : UniqueDiffOnLeaves I) (hp : p ∈ S) (ht : t ∈ I) :
    SmoothWithin n (fun z : T × ℝ => P.radialVelocity (A z.1) (γ z.1) I (γ p t) z.2)
      (S ×ˢ I) (p,t) := by
  let x := γ p t
  have hpt : (p,t) ∈ S ×ˢ I := ⟨hp,ht⟩
  let α (q : T) := P.potentialWithin (P.frame x) (A q) s
  -- local connection one-form in the x-frame and x-coordinates
  let c (z : T × X) := (α z.1 z.2).comp ((tangentBundle X).frame x z.2).toContinuousLinearMap
  have hc : SmoothWithin n c (S ×ˢ s) (p,x) := h.smooth_potentials p hp x (h.maps hpt)
  have hc' : SmoothWithin n (fun z : T × ℝ => c (z.1, γ z.1 z.2)) (S ×ˢ I) (p,t) :=
    SmoothWithin.comp (f := fun z : T × ℝ => (z.1, uncurry γ z)) (x := (p,t)) hc
      (smoothWithin_fst.prodMk ((h.smooth_paths _ hpt).of_le (le_self_add)))
      (fun _ hz => ⟨hz.1, h.maps hz⟩)
  let d (z : T × ℝ) := coord x (γ z.1 z.2)
  have hd : SmoothWithin (n+1) d (S ×ˢ I) (p,t) := (smoothAt_coord_self x).comp_smoothWithin (f := uncurry γ) (x := (p,t)) (h.smooth_paths _ hpt)
  have hsl (q : T) : UniqueDiffOn ℝ (Prod.mk q ⁻¹' S ×ˢ I) := by
    by_cases hq : q ∈ S
    · rw [mk_preimage_prod_right hq]
      exact hu.uniqueDiffOn
    · exact fun _ hz => False.elim (hq hz.1)

  have hz := hc'.clm_apply ((hd.fderivWithin_right le_rfl hsl hpt).clm_apply
    (smoothWithin_const (y := (1 : ℝ))))
  suffices he : (fun z : T × ℝ => P.radialVelocity (A z.1) (γ z.1) I x z.2)
      =ᶠ[𝓝[S ×ˢ I] (p,t)]
      (fun z => c (z.1, γ z.1 z.2)
        (fderivWithin ℝ (coord x ∘ γ z.1) (Prod.mk z.1 ⁻¹' S ×ˢ I) z.2 1)) from
    hz.congr_of_eventuallyEq he (he.self_of_nhdsWithin hpt)
  filter_upwards [self_mem_nhdsWithin, h.eventually_smoothFrameWithin hp ht,
    (h.smooth_paths.continuousOn _ hpt) (chartSource_mem x)] with z hz hf hm
  have hm' : γ z.1 z.2 ∈ chartSource x := hm
  have hγ := (h.admissiblePath hz.1).smooth_path _ hz.2
  rw [radialVelocity, potentialWithin_pullWithin hz.2 hu h.uniqueDiffOnLeaves hγ (h.maps_slice hz.1)
      (hf.of_le le_add_self), mk_preimage_prod_right hz.1, ← diffWithin_selfModel,
      diffWithin_comp_smoothAt hz.2 hu (smoothAt_coord hm') hγ]
  change α z.1 (γ z.1 z.2) (diffWithin (γ z.1) I z.2 1) = α z.1 (γ z.1 z.2)
    ((tangentBundle X).frame x _ (diff (coord x) _ (diffWithin (γ z.1) I z.2 1)))
  rw [tangentBundle_inv hm']

end TransportFamily
end Family

open Velocity

namespace AdmissiblePath

variable {A : Connection X G} {γ : ℝ → X}

/-- Small step in a chosen gauge. -/
theorem step (h : P.AdmissiblePath A γ I) (S : Solver G) (hu : UniqueDiffOnLeaves I)
    {x : X} {a b : ℝ} (hab : uIcc a b ⊆ I)
    (hf : ∀ t ∈ uIcc a b, (P.pull γ).SmoothFrameWithin 1 (P.frame x ∘ γ) I t)
    (hv : ContinuousOn (P.radialVelocity A γ I x) (uIcc a b))
    (hm : stretch (P.radialVelocity A γ I x) a b ∈ S.velocities) :
    ∃ f, (∀ t ∈ uIcc a b, (P.pull γ).ParallelWithin (Connection.pullWithin γ I A) f I t) ∧
      f a = P.frame x (γ a) ∧
      (a ≠ b → f b = P.frame x (γ b) * (S.endpoint (stretch (P.radialVelocity A γ I x) a b))⁻¹) := by
  obtain ⟨g,hg,hga,hgb,hd⟩ := S.solve _ a b hv hm
  refine ⟨fun t => (P.frame x ∘ γ) t * (g t)⁻¹, ?_, by simp [hga], fun ne => by simp [hgb ne]⟩
  intro t ht
  rw [parallelW_iff (hab ht) hu (h.regular t (hab ht)) ((hf t ht).mul hg.ginv.smoothWithin) (hf t ht)]
  rw [show (fun t => (P.frame x ∘ γ) t * (g t)⁻¹)⁻¹ * (P.frame x ∘ γ) = g by
        ext
        simp,
      Lie.logDerivativeWithin, diffWithin_eq_diff (hab ht) hu (hg t)]
  exact ContinuousLinearMap.ext_ring (hd t ht)

variable [RegularModel X 1]

private theorem local_reg (h : P.AdmissiblePath A γ I) (hu : UniqueDiffOnLeaves I)
    (t : ℝ) (ht : t ∈ I) :
    ∀ᶠ r in 𝓝[I] t, (P.pull γ).SmoothFrameWithin 1 (P.frame (γ t) ∘ γ) I r ∧
      ContinuousWithinAt (P.radialVelocity A γ I (γ t)) I r := by
  obtain ⟨s,hs,hP,hA,hm⟩ := h.exists_connection_domain
  have g : P.TransportFamily 0 (fun _ : ℝ => A) (fun _ => γ) s univ I := by
    refine hA.transportFamily_const hs (by simpa) ?_ (fun _ hp => hm hp.2)
    rw [zero_add]
    exact h.smooth_path.comp smoothOn_snd (fun _ hp => hp.2)
  have : RegularModel X (0+1) := by rw [zero_add]; infer_instance
  have hp : (0 : ℝ) ∈ univ := trivial
  have hv := g.smoothWithin_radialVelocity hu hp ht
  have hv' : SmoothWithin 0 (P.radialVelocity A γ I (γ t)) I t :=
    SmoothWithin.comp (f := fun r => (0,r)) hv (smoothWithin_const.prodMk smoothWithin_id) (fun _ hr => ⟨hp,hr⟩)
  have hm' : Tendsto (fun r => ((0 : ℝ),r)) (𝓝[I] t) (𝓝[univ ×ˢ I] (0,t)) := by
    rw [nhdsWithin_prod_eq, nhdsWithin_univ]
    exact tendsto_const_nhds.prodMk tendsto_id
  filter_upwards [hv'.eventually, hm'.eventually (g.eventually_smoothFrameWithin_ray hp ht)] with r hr hf
  exact ⟨hf,hr.continuousWithinAt⟩

/-- Horizontal lift with prescribed value, on an arbitrary interval. -/
theorem exists_horizontal (h : P.AdmissiblePath A γ I)
    (hc : Convex ℝ I) (hu : UniqueDiffOnLeaves I) {t : ℝ} (ht : t ∈ I) (z : G) :
    ∃ f, P.Horizontal A γ f I ∧ f t = z := by
  obtain ⟨S⟩ := solver_exists G
  suffices hf : ∃ f, f t = z ∧ ∀ r ∈ I,
      (P.pull γ).ParallelWithin (Connection.pullWithin γ I A) f I r by
    obtain ⟨f,hf,hf'⟩ := hf
    exact ⟨f,parallel_mk hf',hf⟩
  refine Continue.global_extension hc
    (fun _ hr _ _ he hf => hf.congr hr he.symm rfl) ?_ ?_ ht z
  · intro r hr
    obtain ⟨ε,hε,hl⟩ := Metric.mem_nhdsWithin_iff.mp (h.local_reg hu r hr)
    have hh : ContinuousOn (P.radialVelocity A γ I (γ r)) (Metric.ball r ε ∩ I) :=
      fun _ hq => (hl hq).2.mono inter_subset_right
    have hr' : r ∈ Metric.ball r ε ∩ I := ⟨Metric.mem_ball_self hε,hr⟩
    obtain ⟨a,b,hab,hm,hs⟩ := exists_stretch_mem ((convex_ball _ _).inter hc) hr' hh S.mem_nhds_zero
    obtain ⟨f,hf,-⟩ := h.step S hu (hab.trans inter_subset_right)
      (fun _ hq => (hl (hab hq)).1) (hh.mono hab) hs

    have hb : Metric.ball r ε ∩ I ∈ 𝓝[I] r :=
      inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds r hε)) self_mem_nhdsWithin
    obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhdsWithin_iff.mp (nhdsWithin_le_of_mem hb hm)
    refine ⟨_, Continue.Patch.inter_open hc (convex_ball r δ) Metric.isOpen_ball,
      ⟨hr, Metric.mem_ball_self hδ⟩, ?_⟩
    intro q _ c
    refine ⟨fun r => f r * ((f q)⁻¹ * c), by group, ?_⟩
    intro b hb
    exact (hf b (hs ⟨hb.2,hb.1⟩)).mul_const hb.1 hu (h.regular _ hb.1) _
  · intro u hu' f g hf hg r hr e q hq
    have he := parallelW_ratio hu'.convex hu'.sub hu h.regular hf hg hq hr
    rwa [e, inv_mul_cancel, inv_mul_eq_one] at he

end AdmissiblePath
end Yamabe.Manifolds.Bundle

end

end

end OAI
