module

public import OAI.Yamabe.Uhlenbeck.CompactnessArgument
public import OAI.Yamabe.Uhlenbeck.LeafRemoval
public import OAI.Yamabe.Manifolds.HalfSpaceChart
public import Mathlib.Order.Filter.Ultrafilter.Basic
import OAI.Yamabe.Manifolds.Parametric.Basic
import OAI.Yamabe.Manifolds.Space.Basic
import OAI.Yamabe.Manifolds.SmoothPaths
import OAI.Yamabe.Manifolds.ProductModel
import OAI.Yamabe.Manifolds.Bundle.Basic
import OAI.Yamabe.Manifolds.Bundle.ConnectionRegularity
import OAI.Yamabe.Manifolds.Bundle.TransportDependence

namespace OAI

/-!
Two connections related by a gauge transformation off
the limit leaf. Where both connections extend, so does the gauge.
Proof: fix its limit at one basepoint (by compactness), and parallel
transport in a contracting neighborhood.
-/

namespace Yamabe.Uhlenbeck.Compactness.Extension
open Manifolds Filter Topology Set
open scoped Yamabe.NormedInstances

set_option maxSynthPendingDepth 8

section Laws

variable {X E : Type} [TopologicalSpace X] [Space X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Model X E] [RegularModel X ⊤]
  {G : Type} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]

theorem on_open {P : Bundle X G} {A : Connection X G} {s : Set X} (hs : IsOpen s)
    (h : ∀ y ∈ s, P.RegularAt ⊤ y ∧ P.SmoothConnectionAt ⊤ A y) :
    P.RegularOn ⊤ s ∧ P.SmoothConnectionOn ⊤ A s :=
  ⟨fun y hy => (h y hy).1.regularWithin,
    fun y hy => (h y hy).2.smoothConnectionWithin hy (uniqueDiffOnLeaves_of_isOpen hs) ((h y hy).1.of_le le_top)⟩

theorem PT_smooth {P : Bundle X G} {A : Connection X G} {s : Set X} {γ : X → ℝ → X} :
    IsOpen s →
    (∀ y ∈ s, P.RegularAt ⊤ y ∧ P.SmoothConnectionAt ⊤ A y) →
    SmoothOn ⊤ (Function.uncurry γ) (s ×ˢ univ) →
    MapsTo (Function.uncurry γ) (s ×ˢ univ) s →
    ∀ y ∈ s,
      (P.pull (fun x => γ x 0)).SmoothBundleMapAt (P.pull (fun x => γ x 1)) ⊤
        (fun x => P.parallelTransport A (γ x)) y := by
  intro hs h hγ hm y hy
  obtain ⟨hp, ha⟩ := on_open hs h
  have sub : s ×ˢ Icc (0:ℝ) 1 ⊆ s ×ˢ univ := fun _ h => ⟨h.1, trivial⟩
  exact (ha.smoothBundleMapOn_parallelTransport (uniqueDiffOnLeaves_of_isOpen hs) (hp.of_le le_top)
    ((hγ.mono sub).of_le le_top)
    (fun _ h => hm (sub h))).smoothBundleMapAt (hs.mem_nhds hy)

theorem PT_related {P Q : Bundle X G} {A B : Connection X G} {k : X → G} {s : Set X} {γ : ℝ → X} :
    IsOpen s →
    (∀ y ∈ s, P.RegularAt ⊤ y ∧ P.SmoothConnectionAt ⊤ A y) →
    (∀ y ∈ s, Q.RegularAt ⊤ y ∧ Q.SmoothConnectionAt ⊤ B y) →
    (∀ y ∈ s, P.SmoothBundleMapAt Q ⊤ k y ∧ P.gauge Q k A y = B y) →
    Smooth ⊤ γ →
    (∀ t, γ t ∈ s) →
    Q.parallelTransport B γ = k (γ 1) * P.parallelTransport A γ * (k (γ 0))⁻¹ := by
  intro hs h h' hk hγ hm
  obtain ⟨hp, ha⟩ := on_open hs h
  have ud := uniqueDiffOnLeaves_of_isOpen hs
  refine Bundle.parallelTransport_gaugeWithin ud (hp.of_le le_top) ((on_open hs h').1.of_le le_top) ha
    (fun y hy => ((hk y hy).1.of_le le_top).smoothBundleMapWithin)
    ?_ (hγ.of_le le_top).smoothOn (fun t _ => hm t)
  intro y hy
  exact (hk y hy).2.symm.trans
    (Bundle.gaugeWithin_mono_of_mem_nhdsWithin hy ud uniqueDiffOnLeaves_univ univ_mem
      ((hk y hy).1.of_le le_top)).symm

end Laws

variable {I : Type} {l : Filter I}

open Space in
/-- For a map from a cloud into a space, continuity suffices. -/
theorem sm_cloud {Y : Type} [TopologicalSpace Y] [Space Y]
    {f : FilterLimit l → Y} (h : Continuous f) : Smooth ⊤ f := by
  intro p
  refine ⟨Eventually.of_forall fun q =>
    ⟨h.continuousAt.continuousWithinAt,
     ⟨parameter ∘ f, Eventually.of_forall fun _ => (continuous_parameter.comp h).continuousAt,
       Eventually.of_forall fun _ => rfl⟩, fun _ _ => ?_⟩⟩
  have hq : ContinuousAt (embedding (f q) ∘ f) q :=
    (continuousAt_embedding _).comp h.continuousAt
  have he : ∀ᶠ r in 𝓝 q, ContinuousAt (embedding (f q) ∘ f) r := by
    rcases q with _|⟨i⟩
    · exact FilterLimit.eventually_limitPoint.mpr
        ⟨hq, Eventually.of_forall fun i => FilterLimit.continuousAt_at i⟩
    · rw [FilterLimit.nhds_at]
      exact eventually_pure.mpr hq
  exact ⟨_, Parametric.param he, Eventually.of_forall fun _ => rfl⟩

variable {U : Ultrafilter I}
  {X : Type} [TopologicalSpace X] [Space X]
  {G : Type} [Group G] [TopologicalSpace G] [Space G]

local notation "C" => FilterLimit (U : Filter I)
local notation "F" => FilterLimit (U : Filter I) × X

omit [TopologicalSpace X] [Space X] in
/-- Extend the gauge value at the center continuously in bundle coordinates. -/
theorem center [CompactSpace G]
    (P Q : Bundle F G) (k : F → G) (x : X) :
    ∃ h : C → G, (P.pull (fun p => (p, x))).SmoothBundleMapAt (Q.pull (fun p => (p, x))) ⊤ h .limitPoint ∧
      ∀ p, p ≠ .limitPoint → h p = k (p, x) := by
  let a : C → G := fun p => P.frame (.limitPoint, x) (p, x)
  let b : C → G := fun p => Q.frame (.limitPoint, x) (p, x)
  let z : I → G := fun i => (b (.at i))⁻¹ * k (.at i, x) * a (.at i)
  obtain ⟨g, hg⟩ : ∃ g, Tendsto z (U : Filter I) (𝓝 g) := by
    exact ⟨_, (U.map z).le_nhds_lim⟩
  let f : C → G := FilterLimit.extend z g
  have hf := sm_cloud (f := f) (FilterLimit.continuous_extend.mpr hg)
  refine ⟨fun p => b p * f p * (a p)⁻¹, ?_, ?_⟩
  · change SmoothAt ⊤ (fun p => (b p)⁻¹ * (b p * f p * (a p)⁻¹) * a p) .limitPoint
    simpa [mul_assoc] using hf .limitPoint
  · rintro (_|⟨i⟩) hp
    · exact (hp rfl).elim
    · simp [f, z, mul_assoc]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Model X E]

/-- A contracting neighborhood, preserving cloud coordinate.
We enforce endpoint identities everywhere, since they are used as
pullback maps for bundles. -/
theorem contract {w : Set F} {x : X} (hx : BoundaryChartAt ⊤ x)
    (hw : w ∈ 𝓝 (.limitPoint, x)) :
    ∃ v, IsOpen v ∧ (.limitPoint, x) ∈ v ∧ v ⊆ w ∧
      ∃ γ : F → ℝ → F, SmoothOn ⊤ (Function.uncurry γ) (v ×ˢ univ) ∧
        MapsTo (Function.uncurry γ) (v ×ˢ univ) v ∧
        (∀ p, γ p 0 = (p.1, x)) ∧ (∀ p, γ p 1 = p) ∧ ∀ p t, (γ p t).1 = p.1 := by
  classical
  rw [nhds_prod_eq] at hw
  obtain ⟨a, ha, b, hb, hab⟩ := mem_prod_iff.mp hw
  obtain ⟨u, hu, xu, ub, γ, hγ, e0, e1, maps, -⟩ := hx.exists_contract hb
  let v := interior a ×ˢ u
  refine ⟨v, isOpen_interior.prod hu, ⟨mem_interior_iff_mem_nhds.mpr ha, xu⟩,
    fun _ hp => hab ⟨interior_subset hp.1, ub hp.2⟩, ?_⟩
  refine ⟨fun p t => (p.1, if p.2 ∈ u then γ (p.2, t)
      else if t = 0 then x else p.2), ?_, ?_, ?_, ?_, fun _ _ => rfl⟩
  · have h : SmoothOn ⊤ (fun z : F × ℝ => (z.1.1, γ (z.1.2, z.2))) (v ×ˢ univ) :=
      smoothOn_fst.fst.prodMk (hγ.comp (smoothOn_fst.snd.prodMk smoothOn_snd)
        (fun _ hz => ⟨hz.1.2, hz.2⟩))
    exact h.congr fun z hz => by simp [Function.uncurry, hz.1.2]
  · intro z hz
    simp only [Function.uncurry, hz.1.2, ↓reduceIte]
    exact ⟨hz.1.1, maps ⟨hz.1.2, hz.2⟩⟩
  · intro p
    by_cases h : p.2 ∈ u
    · simp [h, e0 _ h]
    · simp [h]
  · intro p
    by_cases h : p.2 ∈ u
    · simp [h, e1 _ h]
    · simp [h]

variable [RegularModel X ⊤] [LieGroup G]

/-- The local regularity hypotheses persist near the missing point. -/
theorem regular_near {P : Bundle F G} {A : Connection F G} {z : F}
    (hp : P.RegularAt ⊤ z) (ha : P.SmoothConnectionAt ⊤ A z) :
    ∀ᶠ y in 𝓝 z, P.RegularAt ⊤ y ∧ P.SmoothConnectionAt ⊤ A y := by
  have h := Bundle.SmoothConnectionWithin.eventually ha uniqueDiffOnLeaves_univ hp
  rw [nhdsWithin_univ] at h
  exact hp.eventually.and h

variable [CompactSpace G]

theorem fillable_miss
    {s : Set F} {x : X} (hs : s ∈ 𝓝 (.limitPoint, x))
    (hx : BoundaryChartAt ⊤ x) :
    Fillable G (regularSlices s) (.limitPoint, x) := by
  intro P Q A B k hp hq ha hb hk
  let z : F := (.limitPoint, x)
  -- Work on a contracting neighborhood where k respects the
  -- connections on all live points.
  have hw : {y | y ∈ s ∧ (P.RegularAt ⊤ y ∧ P.SmoothConnectionAt ⊤ A y) ∧
      (Q.RegularAt ⊤ y ∧ Q.SmoothConnectionAt ⊤ B y) ∧
      (y ∈ regularSlices s → P.SmoothBundleMapAt Q ⊤ k y ∧ P.gauge Q k A y = B y)} ∈ 𝓝 z :=
    Eventually.and hs ((regular_near hp ha).and
      ((regular_near hq hb).and (eventually_nhdsWithin_iff.mp hk)))
  obtain ⟨v, hv, hz, incl, γ, hγ, maps, e0, e1, e⟩ := contract hx hw
  -- Each parallelTransport is a smooth isomorphism from the center to the given point.
  let b (y : F) : F := (y.1, x)
  have hP : (P.pull b).SmoothBundleMapAt P ⊤ (fun y => P.parallelTransport A (γ y)) z := by
    have h := PT_smooth hv (fun _ hy => (incl hy).2.1) hγ maps z hz
    simp only [e0, e1] at h
    exact h
  have hQ : (Q.pull b).SmoothBundleMapAt Q ⊤ (fun y => Q.parallelTransport B (γ y)) z := by
    have h := PT_smooth hv (fun _ hy => (incl hy).2.2.1) hγ maps z hz
    simp only [e0, e1] at h
    exact h
  obtain ⟨k₀, hk₀, ek₀⟩ := center P Q k x
  have hc : (P.pull b).SmoothBundleMapAt (Q.pull b) ⊤ (fun y => k₀ y.1) z := by
    have h := hk₀.pull (a := Prod.fst) (y := z) smoothAt_fst
    exact h
  refine ⟨_, (hQ.mul hc).mul hP.inv, ?_⟩
  rw [EventuallyEq, eventually_nhdsWithin_iff]
  filter_upwards [hv.mem_nhds hz] with y hy hu
  -- On live points this transport formula recovers k.
  have sm : Smooth ⊤ (γ y) := by
    have so := hγ.comp (s := univ) (f := Prod.mk y)
      (smoothOn_const.prodMk smoothOn_id) (fun _ ht => ⟨hy, ht⟩)
    exact fun t => so t trivial
  have mlive (t) : γ y t ∈ regularSlices v :=
    ⟨maps (x := (y, t)) ⟨hy, trivial⟩, fun h => hu.2 ((e y t).symm.trans h)⟩
  rw [PT_related (regularSlices_open hv)
      (fun _ hy => (incl hy.1).2.1) (fun _ hy => (incl hy.1).2.2.1)
      (fun _ hy => (incl hy.1).2.2.2 ⟨(incl hy.1).1, hy.2⟩) sm mlive,
      e0, e1, ek₀ _ hu.2]
  simp [mul_assoc]

public theorem fillable_cloud
    {s : Set F} (hs : IsOpen s)
    (hf : ∀ x, (.limitPoint, x) ∈ s → BoundaryChartAt ⊤ x) :
    ∀ p ∈ s, Fillable G (regularSlices s) p := by
  rintro ⟨_|⟨i⟩, x⟩ hp
  · exact fillable_miss (hs.mem_nhds hp) (hf x hp)
  · exact fillable_of_mem G ⟨hp, FilterLimit.at_ne_limitPoint i⟩

end Yamabe.Uhlenbeck.Compactness.Extension

end OAI
