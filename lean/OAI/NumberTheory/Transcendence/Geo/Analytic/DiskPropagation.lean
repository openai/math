module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.Chart
public import Mathlib.Topology.GDelta.Basic
import OAI.NumberTheory.Transcendence.Curves.PathTopology
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Propagation along holomorphic disks

One-variable continuation propagates a local property throughout a connected
complex manifold. For countably many such predicates, Baire category and
coordinate-line slicing give a single point at which each valid predicate
holds throughout the manifold.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.Geo.Analytic

open OAI.NumberTheory.Transcendence.Analytic
open Metric Filter Function
open scoped _root_.Topology

variable {X : Type} [TopologicalSpace X] [Plots X]

/-- A predicate propagates along holomorphic disks if its validity on a nonmeagre
subset of a connected parameter domain implies its validity on the whole domain. -/
@[expose] def PropagatesAlongHolomorphicDisks (P : X → Prop) : Prop :=
  ∀ {D : Set ℂ} (_ : IsOpen D) (_ : IsPreconnected D)
    {f : ℂ → X} (_ : HolOn f D)
    {W : Set ℂ} (_ : ¬ IsMeagre W) (_ : W ⊆ D)
    (_ : ∀ z ∈ W, P (f z)), ∀ z ∈ D, P (f z)

/-- Validity on a neighborhood propagates to a preconnected complex manifold. -/
theorem PropagatesAlongHolomorphicDisks.of_eventually [PreconnectedSpace X] [CManifold X]
    {P : X → Prop} (h : PropagatesAlongHolomorphicDisks P)
    {x : X} (g : ∀ᶠ y in 𝓝 x, P y) (u : X) : P u := by
  let V := interior {y | P y}
  suffices Set.univ ⊆ V from interior_subset (this (Set.mem_univ u))
  refine isPreconnected_univ.subset_of_closure_inter_subset isOpen_interior
    ⟨x, trivial, mem_interior_iff_mem_nhds.mpr g⟩ ?_
  rintro v ⟨hv, _⟩
  obtain ⟨e, hv'⟩ := hasDim_cdim v
  obtain ⟨d, hv', -, -, -, _, -, t⟩ := e.exists_disk hv' univ_mem
  have co : Convex ℝ d.target := t.symm ▸ convex_ball ..
  obtain ⟨y, hy, yP⟩ := mem_closure_iff.mp hv _ d.open_source hv'
  refine mem_interior_iff_mem_nhds.mpr (mem_of_superset (d.open_source.mem_nhds hv') ?_)
  intro z hz
  let f : ℂ →ᵃ[ℂ] _ := AffineMap.lineMap (d y) (d z)
  have a (w) : AnalyticAt ℂ f w :=
    (analyticAt_id.fun_smul analyticAt_const).fun_add analyticAt_const
  have op := d.open_target.preimage (continuous_iff_continuousAt.mpr
    (fun w => (a w).continuousAt))
  have conn : IsPreconnected (f ⁻¹' d.target) :=
    (co.affine_preimage (E := ℂ) ⟨f,f.linear.restrictScalars ℝ,f.map_vadd'⟩).isPreconnected
  have hol : HolOn (d.symm ∘ f) (f ⁻¹' d.target) :=
    fun _ hw => (d.symm_regAt hw).comp (holAt_of_analyticAt (a _))
  have zero : 0 ∈ f ⁻¹' d.target := by simp [f, hy]
  have ev := (hol zero).continuousAt (show _ ∈ _ from
    mem_interior_iff_mem_nhds.mp (by simpa [f, hy] using yP))
  obtain ⟨W, s, o, w⟩ := _root_.mem_nhds_iff.mp (inter_mem (op.mem_nhds zero) ev)
  have k := h op conn hol (not_isMeagre_of_isOpen o ⟨0, w⟩)
    (s.trans Set.inter_subset_left) (fun _ hz => (s hz).2)
    1 (by simp [f, hz])
  simpa [f, hz] using k

variable {J : Type} [Countable J] (R : J → X → Prop) (hR : ∀ j, PropagatesAlongHolomorphicDisks (R j))
include hR

private lemma exists_propagationPointOnBall {n : ℕ} {x : Fin n → ℂ} {r} (hr : 0 < r)
    {p : (Fin n → ℂ) → X} (hp : HolOn p (ball x r)) (S : Finset (Fin n)) :
    ∃ y : ball x r, ∀ j,
      (∀ v : ball x r, (∀ i ∈ S, v.val i = y.val i) → R j (p v.val)) →
      ∀ v : ball x r, R j (p v.val) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨⟨_,mem_ball_self hr⟩, fun _ a v => a v (by simp)⟩
  | @insert k S hk ih =>
    obtain ⟨y, ih⟩ := ih
    let D := ball (x k) r
    let Rest (j : J) (z : ℂ) := ∀ v : ball x r,
      (∀ i ∈ S, v.val i = y.val i) → v.val k = z → R j (p v.val)
    let Bad (j : J) := {z ∈ D | Rest j z ∧ ¬ ∀ v : ball x r, R j (p v.val)}
    have line (v : ball x r) : Set.MapsTo (update v.val k) D (ball x r) := by
      intro z hz
      refine (dist_pi_lt_iff hr).mpr fun i => ?_
      rcases eq_or_ne i k with rfl|ne
      · rw [update_self]; exact hz
      rw [update_of_ne ne]
      exact (dist_pi_lt_iff hr).mp v.property _
    have ne {i} (hi : i ∈ S) : i ≠ k := fun e => hk (e ▸ hi)
    have small (j : J) : IsMeagre (Bad j) := by
      by_contra big
      obtain ⟨_, _, _, no⟩ : (Bad j).Nonempty := Set.nonempty_iff_ne_empty.mpr fun e =>
        big (e ▸ IsMeagre.empty)
      refine no (ih j fun v hv => ?_)
      have a : AnalyticOnNhd ℂ (update v.val k) D := by
        intro z _
        apply AnalyticAt.pi
        intro i
        rcases eq_or_ne i k with rfl|e
        · simp only [update_self]; exact analyticAt_id
        simp [update_of_ne e, analyticAt_const]
      have hz : v.val k ∈ D := (dist_pi_lt_iff hr).mp v.property _
      have hol : HolOn (p ∘ update v.val k) D :=
        fun _ z => (hp (line v z)).comp (holAt_of_analyticAt (a _ z))
      have g := hR j isOpen_ball (convex_ball ..).isPreconnected hol big (fun _ => And.left)
        (fun z h => h.2.1 ⟨_, line v h.1⟩ (fun i hi => (update_of_ne (ne hi) ..).trans (hv i hi))
          (by simp)) _ hz
      simpa using g
    have not : ¬ D ⊆ ⋃ j, Bad j := fun s =>
      not_isMeagre_of_isOpen isOpen_ball (nonempty_ball.mpr hr) ((isMeagre_iUnion small).mono s)
    obtain ⟨z, hz, good⟩ := Set.not_subset.mp not
    refine ⟨⟨_, line y hz⟩, fun j hyp => ?_⟩
    by_contra no
    refine good (Set.mem_iUnion.mpr ⟨j, hz, ?_, no⟩)
    intro v hv eq
    refine hyp v fun i hi => ?_
    rcases Finset.mem_insert.mp hi with rfl|h
    · simp [eq]
    exact (hv i h).trans (update_of_ne (ne h) ..).symm

/-- A countable family of disk-propagating predicates admits a point at which each
predicate that holds is valid throughout the connected manifold. -/
theorem exists_point_of_countable_diskPropagation [ConnectedSpace X] [CManifold X] :
    ∃ v, ∀ j, R j v → ∀ u, R j u := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨e, hx⟩ := hasDim_cdim x
  obtain ⟨r, hr, s⟩ := isOpen_iff.mp e.open_target _ (e.map_source hx)
  obtain ⟨y, g⟩ := exists_propagationPointOnBall R hR hr (fun _ z => e.symm_regAt (s z)) Finset.univ
  refine ⟨e.symm y.val, fun j h => PropagatesAlongHolomorphicDisks.of_eventually (hR j) (x := x) ?_⟩
  filter_upwards [e.open_source.eventually_mem hx,
    (e.continuousAt hx) (ball_mem_nhds _ hr)] with z hz zz
  rw [← e.left_inv hz]
  refine g j ?_ ⟨_, zz⟩
  intro v eq
  rwa [show v.val = y.val from funext fun i => eq i (Finset.mem_univ _)]

end OAI.NumberTheory.Transcendence.Geo.Analytic
