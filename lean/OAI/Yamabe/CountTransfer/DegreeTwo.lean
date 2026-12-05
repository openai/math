module

public import OAI.Yamabe.CountTransfer.Hypotheses
public import OAI.Yamabe.RoundSphere.TopologicalSphere
public import OAI.Yamabe.RoundObstruction.DegreeTwo
import OAI.Yamabe.TorusCap.ExceptionalFilling
import OAI.Yamabe.TorusCap.Slope.SlopeFacts
import OAI.Yamabe.CountTransfer.Gluing
import OAI.Yamabe.Clutching.NullRestriction

namespace OAI

/-!
# Realizing the absolute-degree-two count
-/

set_option autoImplicit false

@[expose] public section

namespace Yamabe.CountTransfer

open Manifolds Monopole TorusCap RoundSphere RoundObstruction Clutching Filter

/-- This venue is the new filling in a calibrated comparison
and the full count is of absolute degree two there (more precisely,
the equation there is a DegreeTwoEndpoint with that degree). -/
def CountTwo (X : MeasuredManifold.{0} (Rn 4)) : Prop :=
  ∃ (s : CountTransfer) (ρ ε : ℝ), s.filling .new = X ∧ s.Hypotheses ρ ε ∧
    DegreeTwoEndpoint (s.orientation .new) (s.rotationBundle .new).bundle (s.equation .new)

/-- Auxiliary index and bundle conditions for the count transfer. -/
structure IndexConditions (s : CountTransfer) : Prop where
  grid : ∀ B : Bundle (s.filling .new) SpinGaugeGroup, B.Regular ⊤ → B.rotationBundle = (s.rotationBundle .new).bundle →
    chargeLattice (charge (s.orientation .new) B.adjointGaugeBundle)
  integral : ∀ B : Bundle (s.filling .new) SpinGaugeGroup, B.Regular ⊤ → B.rotationBundle = (s.rotationBundle .new).bundle →
    charge (s.orientation .new) B.adjointGaugeBundle = target → ∀ S,
    Fredholm.HasIntegralCount (s.equation .new) B S

end Yamabe.CountTransfer

end

namespace Yamabe.CountTransfer

open Manifolds Monopole TorusCap RoundSphere RoundObstruction Clutching Filter

private theorem sector_conditions {s : CountTransfer} (ho : s.Compatible)
    (ht : TopologicalSphere (s.filling .new)) (hh : s.IndexConditions) : s.SectorConditions where
  integral B v hm := hh.integral B hm.regular_bundle hm.rot hm.charge
  null B v hm g hg := by
    obtain ⟨t,htm⟩ := Slope.labels_nonempty .new
    exact (ho.setup htm).null ht.puncture hm.toClosedBundle hm.isMark hg

private theorem certified_count {s : CountTransfer} {ρ ε : ℝ} (h : s.Hypotheses ρ ε)
    (hh : s.IndexConditions) (hw : s.HasDegreeTwo) :
    DegreeTwoEndpoint (s.orientation .new) (s.rotationBundle .new).bundle (s.equation .new) where
  regularBundle := (h.rotationBundle _).regular_bundle
  regularEquation := h.filling_equation _
  orientation := h.orientation_filling _
  coercive := h.endpoint.coercive
  degreeTwo := by
    obtain ⟨B, hB, r, c, k⟩ := hw
    refine ⟨B, hB, r, c, h.endpoint.isolatedLocus B hB r c, ?_⟩
    exact (Fredholm.count?_eq_some_iff _).mp k
  noLowerSolutions B hB r := h.endpoint.lower B hB r (hh.grid B hB r)

/-- On a topological sphere, the calibrated stages with sufficient
index and bundle control yield the count. -/
public theorem count_two (X : MeasuredManifold.{0} (Rn 4)) (ht : TopologicalSphere X)
    (H : AdmitsTransfer X)
    (aux : ∀ (s : CountTransfer) (ρ ε : ℝ), s.Hypotheses ρ ε → s.filling .new = X → s.IndexConditions) :
    CountTwo X := by
  unfold AdmitsTransfer at H
  obtain ⟨ρ, hρ, kρ⟩ := (H.and TorusCap.exceptional_filling_degree).exists
  obtain ⟨ε, ⟨s, h, rfl⟩, k⟩ := (hρ.and kρ).exists
  have hh := aux s ρ ε h rfl
  exact ⟨s, ρ, ε, rfl, h, certified_count h hh (k s h (sector_conditions h.compatible ht hh))⟩

end Yamabe.CountTransfer

end OAI
