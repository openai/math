module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.ComponentData
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.FaceSlicing
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.CoverRealization
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Component reading — proof
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity

open Set MetricMesh SurfaceMetric
open MeshCosts (fiberOf)

variable {S : Type} [TopologicalSpace S] {ι : Type}

namespace Flakes

variable {M : Mesh ι} {p : ι → ℂ → S}

lemma slice [T2Space S] [Finite ι] (hp : M.Presents p)
    [DiscreteTopology (ConnectedComponents S)] (a) :
    ∃ N q, Slice M p (a := a) N q := by
  have emb := (wing a).isOpenEmbedding'
  -- As in MeshGluing.Polish, etc.
  /- Also as in mathlib's Topology/Connected/TotallyDisconnected,
     tiny reuse (two-line idiom); that file's notice:
Copyright (c) 2018 Kenny Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kenny Lau, Patrick Massot, Yury Kudryashov
  -/
  have : ConnectedSpace (wing a) := by
    apply isConnected_iff_connectedSpace.mp
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe a
    change IsConnected (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x})
    rw [connectedComponents_preimage_singleton]
    exact isConnected_connectedComponent
  have mem (i) (z) (hz : z ∈ patch) :
      p i z ∈ range (Subtype.val (p := (· ∈ (wing a : Set S)))) ↔ owner p i = a := by
    rw [Subtype.range_val]
    change ConnectedComponents.mk (p i z) = a ↔ _
    rw [MeshCosts.at_fiber hp i hz]; rfl
  obtain ⟨N,q,h,threads,pres⟩ := MeshCosts.pieceThrough hp emb.isEmbedding _ mem
  have cl := isClosed_singleton (x := a) |>.preimage ConnectedComponents.continuous_coe
  exact ⟨N, q, ⟨cl, inferInstance⟩, h, threads, pres, h.closed,
    fun _ => h.bounded,
    fun hg => ⟨fun _ => hg.contDiff _, fun _ => hg.pos _⟩,
    fun {_ _} => inferInstance,
    fun real => threads.realizes pres real (fun i => (h.neg i).symm)
      (h.closed real.closed) contMDiff_subtype_val emb.isLocalHomeomorph,
    fun real => threads.realizes pres.rev real (fun i => (h.rev.neg i).symm)
      (h.rev.closed real.closed) contMDiff_subtype_val emb.isLocalHomeomorph⟩

public theorem facts : Flakes := by
  intro S _ _ ι _ M p hp
  have := hp.compact
  have : Finite (ConnectedComponents S) := by
    apply Finite.of_surjective (fiberOf p)
    intro a
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨i,z,hz,rfl⟩ := hp.surj x
    exact ⟨i, (MeshCosts.at_fiber hp i hz).symm⟩
  exact {
    finite := this
    discrete := inferInstance
    group i _ hz := MeshCosts.at_fiber hp i hz
    reindex := (Equiv.sigmaFiberEquiv (fiberOf p)).bijective
    -- as in earlier MeshCosts.ThriftyProof
    sum _ := (Summable.of_finite.hasSum.tsum_fiberwise (fiberOf p)).tsum_eq
    restrict a := slice hp a
  }

end Flakes

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity
