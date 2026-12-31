module

public import OAI.NumberTheory.Langlands.LatticeModifications.Vocal
public import OAI.NumberTheory.Langlands.LatticeModifications.Vox
public import OAI.NumberTheory.Langlands.LatticeModifications.RayBeam.BeamDir
public import OAI.NumberTheory.Langlands.Velocity
public import OAI.NumberTheory.Langlands.BT.AptAPI

import OAI.NumberTheory.Langlands.Tits

/-!
# Velocity scores of physical labels

Using `VelocityKit`, associate a generic-fiber score to each direction of physical
states. Its action exactly tracks rays, from any probe in the realized states.
In particular a Vocal endows a choir with Vox.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac
open EN Lab ProbabilityTheory _root_.Filter

namespace Vocal

open CategoryTheory.Langlands

variable [GenericKit.{0}] [VelocityKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C]
  [Measured C] [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C]
variable {K : LabelKit} {R : KitRep K (FB C)} {G : Geo K} (V : Vocal R G) {A : Lab K}

def score (ξ : Tits (State G A)) : Score2 (Sb (R.fiber.wire A)) :=
  (R.base A).velocity.symm (titsEnd (fun t => V.draw (ξ.ray 0 t)))

abbrev vox {p : Nat.Primes} {r : RateAtlas K} (q : Choir r G p) (t : Tuner) : Vox r p C where
  wire := R.wire
  weave := R.fiber.sub
  geo := G
  score x := (V.score x.dir).toScore
  choir := q
  tuner := t

namespace Good

variable {V} [BT.AptAPI.{0}] (h : V.Good) (ξ : Tits (State G A))

attribute [local instance] BT.Flat.cat

include h

/-- The image-ray formula, based at any probe. -/
lemma ray (x : State G A) (t : ℝ) :
    ((R.base A).velocity (V.score ξ)).ray (V.draw x) t = V.draw (ξ.ray x t) := by
  rw [score, IsometryEquiv.apply_symm_apply]
  rcases le_total t 0 with ht|ht
  · rw [Tits.ray_nonpos _ _ ht, Tits.ray_nonpos _ _ ht]
  have g (a : State G A) : IsGeoRay (fun s => V.draw (ξ.ray a s)) := by
    intro s t hs ht
    simp only [(h.isometry A).dist_eq]
    exact ξ.isGeoRay a hs ht
  refine Eq.trans ?_ ((g x).asymptotic_bounded
    (titsEnd (fun s => V.draw (ξ.ray 0 s))) (V.draw (ξ.ray 0 0)) (dist x 0) ?_ ht).symm
  · simp only [Tits.ray_zero]
  · filter_upwards [eventually_ge_atTop 0] with s hs
    rw [(g 0).titsEnd_ray hs, (h.isometry A).dist_eq]
    exact ξ.ray_dist_le ..

lemma law :
    (V.score ξ).law = gaussianReal 0 ((dist ξ 0)^2).toNNReal := by
  rw [← LForm.velocity_displacement_one (R.base A) (V.draw 0),
      h.ray, h.disp, dist_comm 0, Tits.dist_ray_base _ _ zero_le_one, one_mul]

lemma velocity_dist (η : Tits (State G A)) :
    dist ((R.base A).velocity (V.score ξ)) ((R.base A).velocity (V.score η)) =
      dist ξ η := by
  apply tendsto_nhds_unique (Tits.tendsto_ratio _ _ (V.draw 0) (V.draw 0))
  simp only [h.ray, (h.isometry A).dist_eq]
  exact Tits.tendsto_ratio ..

lemma score_isometry : Isometry (V.score (A := A)) :=
  Isometry.of_dist_eq fun _ _ => by
    rw [← (R.base A).velocity.dist_eq, h.velocity_dist]

lemma velocity_speed : dist ((R.base A).velocity (V.score ξ)) 0 = dist ξ 0 := by
  have h' := ((R.base A).velocity (V.score ξ)).dist_ray_base (V.draw 0) zero_le_one
  rwa [h.ray,(h.isometry A).dist_eq,Tits.dist_ray_base _ _ zero_le_one,one_mul,one_mul,
    eq_comm] at h'

lemma velocity_busemann (x y : State G A) :
    ((R.base A).velocity (V.score ξ)).busemann (V.draw x) (V.draw y) =
      ξ.busemann x y := by
  unfold Tits.busemann
  simp only [h.ray,(h.isometry A).dist_eq,h.velocity_speed]

lemma score_zero : V.score (A := A) 0 = 0 := by
  apply (R.base A).velocity.injective
  rw [LForm.velocity_zero]
  exact dist_eq_zero.mp ((h.velocity_speed 0).trans (dist_self _))

lemma advance (x : State G A) (t : ℝ) :
    CForm.advance (V.draw x).val ((V.score ξ).scale t) = (V.draw (ξ.ray x t)).val := by
  rw [← h.ray]
  exact (LForm.velocity_ray_val ..).symm

lemma advance_inj (F : Score2 (Sb (R.fiber.wire A))) (x : State G A)
    (he : ∀ t, 0 ≤ t → CForm.advance (V.draw x).val (F.scale t) =
      (V.draw (ξ.ray x t)).val) :
    V.score ξ = F := by
  apply (R.base A).velocity.injective
  refine Tits.unique (V.draw x) fun t ht => ?_
  rw [h.ray]
  exact EBT.Cell.ext ((he t ht).symm.trans (LForm.velocity_ray_val ..).symm)

lemma advance_dir_inj (x : RayBeam (State G A)) (F : Score2 (Sb (R.fiber.wire A)))
    (he : ∀ t, 0 ≤ t → CForm.advance (V.draw (x.point 0)).val (F.scale t) =
      (V.draw (x.point t)).val) :
    V.score x.dir = F := by
  apply h.advance_inj _ _ 0
  intro t ht
  simpa only [x.start,x.dir_ray ht] using he t ht

end Good

end Vocal
end OAI.NumberTheory.Langlands.LatticeModifications
