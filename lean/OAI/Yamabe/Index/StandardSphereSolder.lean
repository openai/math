module

public import OAI.Yamabe.Monopole.SpinAxes
public import OAI.Yamabe.RoundSphere.Spherical
public import OAI.Yamabe.Manifolds.MeasuredManifold
import Mathlib.Analysis.Normed.Module.Connected
import OAI.Yamabe.RoundSphere.SphereTopology
import OAI.Yamabe.RoundSphere.StereographicCharts
import OAI.Yamabe.Manifolds.AtlasConstruction
import OAI.Yamabe.Manifolds.AtlasLocalDifferential
import OAI.Yamabe.Manifolds.Riemannian.Exists
import OAI.Yamabe.Manifolds.Solder.OrientedFrames
import OAI.Yamabe.Manifolds.Orientation.Basic

/-!
# A solder form for the standard four-sphere

Stereographic charts determine an orientation and a solder form on the unit sphere. This gives the
reference manifold for index excision.
-/

namespace OAI

set_option maxSynthPendingDepth 8

namespace Yamabe.Index
open Monopole RoundSphere Manifolds
open Filter Set Topology
open scoped Yamabe.NormedInstances

section Venue

variable {X : Type} [TopologicalSpace X] [Space X]

private def stereographicChart (s : StereographicCharts X) : Patch X E4 where
  source := s.region
  forward := s.inv
  inverse := s.f

private theorem regular_stereographicChart (s : StereographicCharts X) :
    (stereographicChart s).Compatible ⊤ where
  isOpen := s.isOpen
  left _ hx := s.right hx
  continuous_forward := s.continuous_inv
  continuous_inverse := s.continuous.continuousOn
  smoothOn_forward := s.so_inv
  smoothOn_inverse := s.smooth.smoothOn

private theorem target_stereographicChart (s : StereographicCharts X) :
    (stereographicChart s).tgt = univ :=
  eq_univ_of_forall fun y => ⟨s.f y, s.mem y, s.left y⟩

private theorem manifold_standardSphere [Unparameterized X] (h : DiffeomorphicSphere X) :
    ∃ Y : MeasuredManifold.{0} E4, CompactSpace Y ∧ Boundaryless Y ∧ DiffeomorphicSphere Y := by
  have := h.nontrivial
  have := h.compactSpace
  have := h.secondCountableTopology
  have := h.t2Space
  borelize X
  have cover (x : X) : ∃ s : StereographicCharts X, x ∈ (stereographicChart s).source := by
    obtain ⟨p, hp⟩ := exists_ne x
    obtain ⟨s, rfl⟩ := h.punctured p
    exact ⟨s, hp.symm⟩
  choose s hs using cover
  let c (x : X) := stereographicChart (s x)
  let := modelPatches c
  have : RegularModel X ⊤ := by
    refine modelPatches.reg (c := c) hs ?_ (fun x => regular_stereographicChart (s x))
    exact fun x => (regular_stereographicChart (s x)).toTopological.regular_of_open (target_stereographicChart (s x) ▸ isOpen_univ)
  have hfull : Boundaryless X := by
    refine ⟨fun x => (modelPatches.inside_iff (c := c) hs x).mpr ?_⟩
    change (stereographicChart (s x)).tgt ∈ _
    rw [target_stereographicChart]
    exact univ_mem
  exact ⟨MeasuredManifold.of X, h.compactSpace, hfull, h⟩

end Venue

section Orient

variable {X : Type} [TopologicalSpace X] [Space X]

-- Two distinct poles, the second chosen at the center of the first chart.
private theorem connected_chart_overlap (s t : StereographicCharts X) (hp : t.pole = s.f 0) :
    IsPreconnected (s.region ∩ t.region) := by
  have hr : 1 < Module.rank ℝ E4 := by
    rw [← Module.finrank_eq_rank, Rn.finrank]
    norm_num
  have he : s.f '' ({0}ᶜ : Set E4) = s.region ∩ t.region := by
    rw [← s.range]
    change _ = _ ∩ {t.pole}ᶜ
    rw [hp, image_compl_eq_range_sdiff_image s.injective, image_singleton]
    rfl
  rw [← he]
  exact (isConnected_compl_singleton_of_one_lt_rank hr 0).isPreconnected.image _
    s.continuous.continuousOn

variable [Model X E4] [RegularModel X 1]

private theorem orientation_of_stereographicChart (s : StereographicCharts X) :
    ∃ o : Orientation X, o.RegularOn s.region := by
  let p := stereographicChart s
  change ∃ o : Orientation X, o.RegularOn p.source
  have hs : UniqueDiffOnLeaves p.source := uniqueDiffOnLeaves_of_isOpen s.isOpen
  have ht : UniqueDiffOnLeaves p.tgt := by simpa only [p, target_stereographicChart] using (uniqueDiffOnLeaves_univ (X := E4))
  have h := (Orientation.regular_const (Fredholm.LinearOrientation.coordinateOrientation 4)).regularOn (s := p.tgt)
  refine ⟨_, h.pullWithin ((regular_stereographicChart s).smoothOn_forward.of_le le_top) p.maps_forward hs ?_⟩
  intro x hx
  exact (((regular_stereographicChart s).localInverseWithin hx).of_le le_top).diff_bijective (hs x hx) (ht _ (p.maps_forward hx))

private theorem standardSphere_orientation (h : DiffeomorphicSphere X) :
    ∃ o : Orientation X, o.Regular := by
  classical
  obtain ⟨s⟩ := h.stereo
  obtain ⟨t, hp⟩ := h.punctured (s.f 0)
  obtain ⟨os, hs⟩ := orientation_of_stereographicChart s
  obtain ⟨ot, ht⟩ := orientation_of_stereographicChart t
  -- Match the orientations by a constant sign.
  obtain ⟨a, ha⟩ := (hs.mono inter_subset_left).eqOn_smul (ht.mono inter_subset_right)
    (connected_chart_overlap s t hp)
  let o : Orientation X := s.region.piecewise os (a • ot)
  have gs : o.RegularOn s.region := hs.congr (fun _ hx => ite_eq_left hx)
  have gt : o.RegularOn t.region := (ht.smul a).congr (by
    intro x hx
    by_cases hx' : x ∈ s.region
    · exact (ite_eq_left hx').trans (ha ⟨hx', hx⟩)
    · exact ite_eq_right hx')
  refine ⟨o, fun x _ => ?_⟩
  by_cases hx : x ∈ s.region
  · exact (gs x hx).mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (s.isOpen.mem_nhds hx))
  · have hx' : x ∈ t.region := by
      intro e
      apply hx
      rw [show x = _ from e, hp]
      exact s.mem 0
    exact (gt x hx').mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (t.isOpen.mem_nhds hx'))

end Orient

/-- A spherical venue with a solder, for the reference side of excision. -/
public theorem exists_standardSphere_solderForm :
    ∃ X : MeasuredManifold.{0} E4, CompactSpace X ∧ Boundaryless X ∧ DiffeomorphicSphere X ∧
      ∃ (P : Bundle X SO4) (θ : Solder X E4), P.Regular ⊤ ∧ P.SmoothSolder ⊤ θ := by
  have h : DiffeomorphicSphere S4 := ⟨Homeomorph.refl _, smooth_id, smooth_id⟩
  obtain ⟨X, hc, hf, hs⟩ := manifold_standardSphere h
  obtain ⟨o, ho⟩ := standardSphere_orientation hs
  obtain ⟨g, hg⟩ := Riemannian.exists_smoothMetric_top X
  obtain ⟨P, hP, θ, hθ, _⟩ := Solder.exists_initial_univ Rn.finrank hg ho
  exact ⟨X, hc, hf, hs, P, θ, hP, hθ⟩

end Yamabe.Index

end OAI
