module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Fuse
public import OAI.NumberTheory.Langlands.LatticeModifications.FaceTime
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabLinear

/-! # Aligned mane on bare floatwheel and yaw-zero paid harness -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open DG Lab Filter Supply PIT Emission XP
open scoped Ac Topology

set_option backward.isDefEq.lazyProjDelta false


open Probe

private lemma straight {σ τ : Type} [Finite σ]
    (s : Stencil σ τ) (h : s.origin = 0) :
    s.route = Route.ofRat s.mat := by
  refine Route.ext fun z => ?_
  simp [Stencil.route_apply,h]

lemma window_enters (F : Face) :
    (F.window F).route.Enters (orthant F) F.cone := by
  rw [Face.window_route,Face.route_self]
  exact Route.enters_id _

lemma window_label (F : Face) :
    (F.window F).label = id := by
  funext v
  rw [Stencil.label,Face.window_mat,Face.extendTo_self]
  exact zero_add _

variable {σ : Type} [Finite σ]

abbrev costencil (F : Face) (L : Daylot σ) :=
  Fee.stencil F (colorless ∘ L.ray)

lemma mane (L : Daylot σ) (F : Face) (u) :
    (costencil F L).route u = railPath F ((L.stencil F).route u) := by
  have m : (costencil F L).mat = (only ℚ).comp (L.stencil F).mat := by
    refine Euler.linearMap_ext fun i => ?_
    rw [Stencil.mat_axis,LinearMap.comp_apply,Stencil.mat_axis]
    rfl
  rw [straight _ rfl, straight (L.stencil F) rfl,m,Route.ofRat_comp]
  rfl


variable {K : Ac.{0}} [Tensor K] {I : Type} {T : Theme I}
  {x : Years K T} {b : x.Buttons} {m : T.Records} {L : Daylot σ}
  (z : x.Floatwheel b m L)

abbrev harness :=
  Forge.Wheel.ruler z (dial (colorless ∘ L.ray))

lemma harness_tag (i) :
    (harness z).tag i = Entry.net (L.width i.level) := by
  have eq : dial (I := I) (colorless ∘ L.ray) = fun i => (L.ray i).path :=
    funext fun _ => pace_zero _
  rw [harness,eq]
  exact Atlas.tag_net ..

lemma harness_zero i : ((harness z).tag i).yaw = 0 := by
  rw [harness_tag]
  rfl

lemma harness_width i : ((harness z).tag i).width = (z.ruler.tag i).width := by
  rw [harness_tag,z.tag_net]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
