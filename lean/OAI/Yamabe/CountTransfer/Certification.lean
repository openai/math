module

public import OAI.Yamabe.CountTransfer.Calibrated
public import OAI.Yamabe.RoundSphere.TopologicalSphere
public import OAI.Yamabe.CountTransfer.Integrality
import OAI.Yamabe.CountTransfer.Charge
import OAI.Yamabe.Manifolds.FramedBundle.Basic
import OAI.Yamabe.Localization.ModelCharge
import OAI.Yamabe.TorusCap.DiskBundleGeometry.CoframeIdentities
import OAI.Yamabe.Manifolds.BumpExistence
import OAI.Yamabe.RoundSphere.BundleClassification
import OAI.Yamabe.Index.TopologicalSphereIndex
import OAI.Yamabe.Index.DiagonalTwist
import OAI.Yamabe.Fredholm.MonopoleCount
import OAI.Yamabe.TorusCap.Slope.SlopeFacts
import OAI.Yamabe.CountTransfer.Gluing
import OAI.Yamabe.Clutching.NullRestriction

/-!
# Certification of the count on a given stage

Here we use the topology of the new filling and compute the charge
of its split structure. We supply bundle, index and orientation
features needed for the count-transfer argument, then obtain our
certificate from the output of that argument.
-/

noncomputable section

namespace OAI.Yamabe.CountTransfer

open Manifolds Monopole TorusCap RoundSphere RoundObstruction Clutching

variable {s : CountTransfer} {ρ ε : ℝ}

/-! ## Charge of split structure -/

/-- The cap contribution to the charge vanishes: its rim framing
transition function pulls back from a single circle coordinate. -/
private theorem cap_relativeCharge_eq_zero (p : Slope) :
    MarkedFillings.relativeCharge (DiskBundle.tube p) DiskBundle.orient threeTorusOrientation
      ((DiskBundle.framedTangentBundle p).push SpinGaugeGroup.split) = 0 := by
  let f := SpinGaugeGroup.split ∘ DiskBundle.shift p
  have eq : (DiskBundle.framedTangentBundle p).push SpinGaugeGroup.split = ⟨1, fun z => f (z.2 1)⟩ :=
    FramedBundle.ext (Bundle.push_one _) rfl
  rw [eq]
  exact Localization.Seam.ChernWeil.relativeCharge_zero_of_circle
    (SpinGaugeGroup.split.smooth.comp (coframe_identities.sm_shift p))

private theorem canonical_fits (ho : s.Compatible) (p : FillingSide) :
    MarkedFillings.Fits (s.glue p) (s.rotationGluing p)
      ((DiskBundle.framedTangentBundle (s.slope p)).push SpinGaugeGroup.split)
      (s.exteriorBundle.push SpinGaugeGroup.split) (s.canonical p) (SpinGaugeGroup.split ∘ s.capGauge p) := by
  refine ⟨(s.rotationGluing p).push SpinGaugeGroup.split, ⟨(ho.rotation_gluing p).push SpinGaugeGroup.split, ?_⟩,
    rfl, rfl, rfl, rfl⟩
  show (s.rotationGluing p).push (SpinGaugeGroup.rot ∘ SpinGaugeGroup.split) = _
  rw [show SpinGaugeGroup.rot ∘ SpinGaugeGroup.split = id from funext SpinGaugeGroup.rot_split]
  rfl

/-- Consequently the canonical charge depends only on the exterior. -/
private theorem canonical_charge_eq_exterior (ho : s.Compatible) (p : FillingSide) :
    charge (s.orientation p) (s.canonical p).adjointGaugeBundle =
      MarkedFillings.relativeCharge s.exteriorCollar s.exteriorOrientation threeTorusOrientation
        (s.exteriorBundle.push SpinGaugeGroup.split) := by
  rw [ho.add_charge (canonical_fits ho p), cap_relativeCharge_eq_zero, add_zero]

private theorem canonical_charge (h : s.Hypotheses ρ ε) :
    charge (s.orientation .new) (s.canonical .new).adjointGaugeBundle = target := by
  rw [canonical_charge_eq_exterior h.compatible .new, ← canonical_charge_eq_exterior h.compatible .old]
  obtain ⟨a⟩ := h.opening
  obtain ⟨B, _, _, _, hB⟩ := a.seed
  simpa only [hB.deck.push] using hB.charge

/-! ## Classification and integrality at the target charge -/

private theorem isomorphic_at_target_charge (ho : s.Compatible)
    (ht : TopologicalSphere (s.filling .new))
    {B C : Bundle (s.filling .new) SpinGaugeGroup} (hB : B.Regular ⊤) (hC : C.Regular ⊤)
    (r : B.rotationBundle = C.rotationBundle)
    (c : charge (s.orientation .new) B.adjointGaugeBundle = charge (s.orientation .new) C.adjointGaugeBundle) :
    ∃ g, B.Gauge C ⊤ g :=
  (ht.classify _ (ho.oriented _) B hB).2 C hC r.symm c.symm

private theorem integral (h : s.Hypotheses ρ ε) (ht : TopologicalSphere (s.filling .new))
    (B : Bundle (s.filling .new) SpinGaugeGroup) (hB : B.Regular ⊤)
    (r : B.rotationBundle = (s.rotationBundle .new).bundle) (c : charge (s.orientation .new) B.adjointGaugeBundle = target) (S) :
    Fredholm.HasIntegralCount (s.equation .new) B S := by
  have hq : (s.equation .new).RegularBackground B.rotationBundle := r.symm ▸ h.filling_equation _
  refine ⟨?_, fun _ hg _ => Index.gauge_preservesOrientation_on_topologicalSphere ht hB hq hg⟩
  -- For the index we need only compare with the split structure.
  have hc := (canonical_fits h.compatible .new).closedOK
  obtain ⟨g, hg⟩ := isomorphic_at_target_charge h.compatible ht hB hc.regular_bundle
    (r.trans hc.rot.symm)
    (c.trans (canonical_charge h).symm)
  rw [Fredholm.index_iso hB hc.regular_bundle (r.trans hc.rot.symm) hq g hg]
  exact Index.index_twist (h.rotationBundle _).regular_bundle (h.filling_equation _)

/-- The features needed by `TorusCap.exceptional_filling_degree`. -/
public theorem Hypotheses.sectorConditions (h : s.Hypotheses ρ ε)
    (ht : TopologicalSphere (s.filling .new)) :
    s.SectorConditions where
  integral B v hm := integral h ht B hm.regular_bundle hm.rot hm.charge
  null B v hm g hg := by
    -- Gauge restricts trivially up to homotopy on the cap
    -- (using contractibility of punctured new filling).
    obtain ⟨t, htm⟩ := Slope.labels_nonempty (s.slope .new)
    exact (h.compatible.setup (p := .new) htm).null ht.puncture hm.toClosedBundle hm.isMark hg

/-! ## Calibration -/

private theorem certified_count (h : s.Hypotheses ρ ε) (ht : TopologicalSphere (s.filling .new))
    (hdegree : s.HasPredictedDegree) :
    CountedEndpoint (s.orientation .new) (s.rotationBundle .new).bundle
      (s.equation .new) (fillingDegreeFormula s.index) where
  regularBundle := (h.rotationBundle _).regular_bundle
  regularBackground := h.filling_equation _
  orientation := h.orientation_filling _
  coercive := h.endpoint.coercive
  counted := by
    obtain ⟨B, hB, r, c, k⟩ := hdegree
    refine ⟨B, hB, r, c, h.endpoint.isolatedLocus B hB r c, ?_⟩
    exact (Fredholm.count?_eq_some_iff _).mp k
  noLowerSolutions B hB r := h.endpoint.lower B hB r (ht.classify _ (h.oriented _) B hB).1

/-- On a topological sphere the computed degree certifies the count on every bundle at target charge. -/
public theorem Hypotheses.certificate_of_degree (h : s.Hypotheses ρ ε)
    (ht : TopologicalSphere (s.filling .new)) (hdegree : s.HasPredictedDegree) :
    s.Certificate := by
  have hw := certified_count h ht hdegree
  have hc := (canonical_fits h.compatible .new).closedOK
  refine ⟨hw, hc.regular_bundle, hc.rot, canonical_charge h, ?_⟩
  intro B hB r c
  refine ⟨isomorphic_at_target_charge h.compatible ht hB hc.regular_bundle
    (r.trans hc.rot.symm) (c.trans (canonical_charge h).symm),
    (Fredholm.count?_eq_some_iff _).mpr ⟨integral h ht B hB r c _, ?_⟩⟩
  -- The numerical count follows on any such bundle by transport
  -- from the particular bundle C counted by the cap argument.
  obtain ⟨C, hC, rC, cC, _, _, hwC⟩ := hw.counted
  obtain ⟨g, hg⟩ := isomorphic_at_target_charge h.compatible ht hB hC (r.trans rC.symm) (c.trans cC.symm)
  exact Eq.trans (Fredholm.count_iso hB hC (r.trans rC.symm)
    (by rw [r]; exact h.filling_equation _) g hg (.univ _) (.univ _)
    (fun _ _ => Iff.rfl)
    (h.endpoint.isolatedLocus B hB r c) (fun _ _ => Iff.rfl)) hwC

end OAI.Yamabe.CountTransfer

end
