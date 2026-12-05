module

public import OAI.Yamabe.Manifolds.Solder.SolderRotations
import OAI.Yamabe.Manifolds.IsGram.Orientation
import OAI.Yamabe.Manifolds.Bundle.GramLocal
import OAI.Yamabe.Manifolds.BundleTangentRegularity
import OAI.Yamabe.Fredholm.LinearSign
import OAI.Yamabe.Manifolds.Solder.Orientation

namespace OAI

/-!
Initial oriented solder bundle in dimension four. The bundle
can be constructed around any field of pointwise oriented isometries.
We choose local smooth coframes, normalized to agree with that field at
the centers. Their discrepancy with the field provides raw SO(4)
bundle frames. By construction the field is smooth in the bundle.
Comparing again with the same coframes then proves bundle regularity.
-/

@[expose] public section
noncomputable section
namespace Yamabe.Manifolds.Solder

open Set Filter Topology
open Fredholm Monopole
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

variable {X E : Type*} [TopologicalSpace X] [Space X]
  [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q : Bundle X SO4} {n : ℕ∞} {s : Set X} {x : X}

lemma exists_bundle_of_local (θ : Solder X E4) (ht : (tangentBundle X).RegularOn n s)
    (hi : ∀ x ∈ s, (θ x).IsInvertible)
    (h : ∀ x ∈ s, ∃ (k : X → SO4) (τ : Solder X E4), k x = 1 ∧ τ.RegularWithin 1 n s x ∧
      τ.rotate k =ᶠ[𝓝[s] x] θ) :
    ∃ P : Bundle X SO4, P.RegularOn n s ∧ P.SmoothSolderOn n θ s := by
  choose! k τ hk hτ he using h
  let P : Bundle X SO4 := ⟨k⟩
  have hs : P.SmoothSolderOn n θ s := by
    intro x hx
    constructor
    · refine (hτ x hx).1.smoothWithin.congr_of_eventuallyEq_insert ?_
      rw [insert_eq_of_mem hx]
      filter_upwards [he x hx] with y hy
      rw [← hy]
      refine ContinuousLinearMap.ext fun v ↦ ?_
      exact (OrthogonalAction.rot SO4 E4 (k x y)).symm_apply_apply _
    · rw [insert_eq_of_mem hx]
      exact eventually_mem_nhdsWithin.mono hi
  refine ⟨P, ?_, hs⟩
  intro x hx
  refine ⟨hk x hx, ?_⟩
  obtain ⟨hv, hiτ⟩ := hτ x hx
  rw [insert_eq_of_mem hx] at hiτ ⊢
  filter_upwards [eventually_mem_nhdsWithin,
    hv.eventually ((ht x hx).hom Bundle.regularWithin_one),
    eventually_eventually_nhdsWithin.2 hiτ,
    eventually_eventually_nhdsWithin.2 (he x hx)] with y hy hvy hiy hey
  have hτy : (1 : Bundle X SO4).SmoothSolderWithin n (τ x) s y :=
    ⟨hvy, by rw [insert_eq_of_mem hy]; exact hiy⟩
  have hw := hτy.smoothBundleMapWithin_of_rotate_eq (k := k x) (hs y hy)
    (by rw [insert_eq_of_mem hy]; exact hey)
  refine ⟨hk y hy, ?_⟩
  simpa only [Bundle.SmoothBundleMapWithin, Bundle.frame_one, mul_one, Bundle.SmoothFrameWithin] using hw

variable [FiniteDimensional ℝ E] {g : Riemannian X} {o : Orientation X} {d : ℕ}

/-- Local coframe through an oriented isometry, in any dimension. -/
lemma exists_local [RegularModel X 1] (hg : g.SmoothMetricWithin n s x) (ho : o.RegularWithin s x)
    {A : TangentFiber X →L[ℝ] Rn d} (ha : IsGramIso (g x) (Gram.std _) A)
    (hp : LinearOrientation.Pos (o x) (LinearOrientation.coordinateOrientation d) A) :
    ∃ τ : Solder X (Rn d), τ.RegularWithin 1 n s x ∧ τ x = A ∧
      τ.metric =ᶠ[𝓝[insert x s] x] g ∧ τ.orient =ᶠ[𝓝[insert x s] x] o := by
  obtain ⟨τ, hv, he, hi⟩ := hg.exists_local_iso (Bundle.smoothFiberMetricWithin_const (.std (Rn d))) ha
  refine ⟨τ, ⟨hv, hi.mono fun _ h ↦ h.isInvertible⟩, he, hi.mono (fun _ h ↦ h.pull_eq), ?_⟩
  let B (y) := τ y ∘L ((tangentBundle X).frame x y).toContinuousLinearMap
  have hc : ContinuousWithinAt B s x := hv.smoothWithin.continuousWithinAt
  have hpx : LinearOrientation.Pos (o x) (LinearOrientation.coordinateOrientation d) (B x) := by
    unfold B
    rw [he, tangentBundle_frame_self]
    exact hp
  rw [nhdsWithin_insert, EventuallyEq, eventually_sup]
  constructor
  · rw [eventually_pure]
    rw [Solder.orient_eq_iff, he]
    exact hp.cmap_eq
  · filter_upwards [hc.eventually hpx.eventually, ho, mem_nhdsWithin_of_mem_nhds
      ((RegularModel.isOpen 1 x).mem_nhds (RegularModel.mem 1 x))] with y hy hoy hyc
    have hr : LinearOrientation.Pos (o y) (o x) ((tangentBundle X).frame x y).symm.toContinuousLinearMap :=
      ⟨((tangentBundle X).frame x y).symm.bijective, by rw [coe_tangentBundle_frame_symm hyc]; exact hoy⟩
    rw [Solder.orient_eq_iff]
    exact (LinearOrientation.Pos.of_comp_right hy hr.symm).cmap_eq

lemma exists_bundle_of_eq [RegularModel X (n + 1)] (θ : Solder X E4)
    (hg : g.SmoothMetricOn n s) (ho : o.RegularOn s)
    (hm : EqOn θ.metric g s) (he : EqOn θ.orient o s)
    (hi : ∀ x ∈ s, (θ x).IsInvertible) :
    ∃ P : Bundle X SO4, P.RegularOn n s ∧ P.SmoothSolderOn n θ s := by
  apply θ.exists_bundle_of_local (regular_tangentBundle X).regularOn hi
  intro x hx
  have : RegularModel X 1 := reg_of_le (show 1 ≤ n + 1 from le_add_self)
  obtain ⟨τ, hτ, hτx, hτm, hτo⟩ := exists_local (A := θ x) (hg x hx) (ho x hx)
    (by rw [← hm hx]; exact IsGramIso.of_pull _ (hi x hx))
    (by rw [← he hx]; exact θ.pos_orient (hi x hx))
  have hr : τ.rotate (τ.compare θ) =ᶠ[𝓝[s] x] θ := by
    have ht := hτ.2
    rw [insert_eq_of_mem hx] at hτm hτo ht
    filter_upwards [hτm, hτo, ht, eventually_mem_nhdsWithin] with y h h' h'' hy
    exact τ.rotate_compare θ h'' (hi y hy) (h.trans (hm hy).symm) (h'.trans (he hy).symm)
  refine ⟨_, τ, ?_, hτ, hr⟩
  apply τ.eq_of_rotate_eq (x := x) (l := fun _ ↦ 1) (by rw [hτx]; exact hi x hx)
  exact (hr.self_of_nhdsWithin hx).trans hτx.symm

lemma exists_bundle [RegularModel X (n + 1)] (θ : Solder X E4)
    (hm : θ.metric.SmoothMetricOn n s) (ho : θ.orient.RegularOn s)
    (hi : ∀ x ∈ s, (θ x).IsInvertible) :
    ∃ P : Bundle X SO4, P.RegularOn n s ∧ P.SmoothSolderOn n θ s :=
  θ.exists_bundle_of_eq hm ho (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hi

lemma exists_initial [RegularModel X (n + 1)] (hd : Module.finrank ℝ E = 4)
    (hg : g.SmoothMetricOn n s) (ho : o.RegularOn s) :
    ∃ P : Bundle X SO4, P.RegularOn n s ∧ ∃ θ : Solder X E4, P.SmoothSolderOn n θ s ∧
      EqOn θ.metric g s ∧ EqOn θ.orient o s := by
  choose! θ hm hp using fun x hx ↦
    (hg x hx).isGram.exists_pos_iso_std (o x) (LinearOrientation.coordinateOrientation 4) (hd.trans Rn.finrank.symm)
  have hm' : EqOn (metric θ) g s := fun x hx ↦ (hm x hx).pull_eq
  have ho' : EqOn (orient θ) o s :=
    fun x hx ↦ (orient_eq_iff ..).mpr (hp x hx).cmap_eq
  obtain ⟨P, hP, hθ⟩ := exists_bundle_of_eq θ hg ho hm' ho'
    (fun x hx ↦ (hm x hx).isInvertible)
  exact ⟨P, hP, θ, hθ, hm', ho'⟩

lemma exists_initial_univ [RegularModel X (n + 1)] (hd : Module.finrank ℝ E = 4)
    (hg : g.SmoothMetric n) (ho : o.Regular) :
    ∃ P : Bundle X SO4, P.Regular n ∧ ∃ θ : Solder X E4, P.SmoothSolder n θ ∧
      θ.metric = g ∧ θ.orient = o := by
  obtain ⟨P, hP, θ, hθ, hm, he⟩ := exists_initial hd hg.smoothFiberMetricOn ho
  exact ⟨P, fun x ↦ hP x trivial, θ, fun x ↦ hθ x trivial,
    funext fun _ ↦ hm trivial, funext fun _ ↦ he trivial⟩

end Yamabe.Manifolds.Solder

end

end

end OAI
