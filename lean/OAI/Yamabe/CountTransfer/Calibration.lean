module

public import OAI.Yamabe.CountTransfer.Calibrated
public import OAI.Yamabe.RoundSphere.TopologicalSphere
public import OAI.Yamabe.RoundSphere.Spherical
import OAI.Yamabe.CountTransfer.Certification
import OAI.Yamabe.TorusCap.ExceptionalFilling
import OAI.Yamabe.RoundObstruction.EndpointInvariance

/-!
# The unconditional count

On our new filling, a topological sphere, there is only one combined
structure at target charge over the rotation structure of the stage,
up to isomorphism, and we obtain the count there.
-/

namespace OAI.Yamabe.CountTransfer

open Manifolds TorusCap RoundSphere RoundObstruction Filter

/-- On a topological sphere, count transfer gives the prescribed absolute degree. -/
public theorem calibrated_of_transfer (k : ℕ) (X : MeasuredManifold.{0} E4) (ht : TopologicalSphere X)
    (H : AdmitsTransfer k X) : Calibrated k X := by
  unfold AdmitsTransfer at H
  -- Choose tolerances jointly for stage existence and applicability
  -- of the cap result.
  obtain ⟨ρ, hρ, kρ⟩ := (H.and (TorusCap.exceptional_filling_degree k)).exists
  obtain ⟨ε, ⟨s, rfl, h, rfl⟩, w⟩ := (hρ.and kρ).exists
  have hdegree := w s rfl h ht (h.sectorConditions ht)
  exact ⟨s, ρ, ε, rfl, h, rfl, h.certificate_of_degree ht hdegree⟩

/-- The calibrated count obstructs smooth sphericity. -/
public theorem Calibrated.not_diffeomorphic_sphere {k : ℕ} {X : MeasuredManifold.{0} E4}
    (h : Calibrated k X) :
    ¬ DiffeomorphicSphere X := by
  obtain ⟨s, _, _, rfl, _, rfl, hc⟩ := h
  exact hc.endpoint.not_diffeomorphicSphere (fillingDegreeFormula_ne_zero _)

end OAI.Yamabe.CountTransfer
