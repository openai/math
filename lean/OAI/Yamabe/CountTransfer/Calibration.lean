module

public import OAI.Yamabe.CountTransfer.DegreeTwo
public import OAI.Yamabe.Monopole.SpinGauge
import OAI.Yamabe.CountTransfer.Charge
import OAI.Yamabe.Manifolds.FramedBundle.Basic
import OAI.Yamabe.Localization.ModelCharge
import OAI.Yamabe.TorusCap.DiskBundleGeometry.CoframeIdentities
import OAI.Yamabe.Manifolds.BumpExistence
import OAI.Yamabe.RoundSphere.BundleClassification
import OAI.Yamabe.RoundSphere.RadialSegments
import OAI.Yamabe.Index.OrientationSign
import OAI.Yamabe.Index.FramedPositivity
import OAI.Yamabe.Index.DiagonalTwist
import OAI.Yamabe.Fredholm.MonopoleCount
import OAI.Yamabe.RoundObstruction.RoundContradiction

namespace OAI

/-!
# The unconditional absolute-degree-two count

On our new filling, a topological sphere, there is only one combined
structure at target charge over the rotation structure of the stage,
up to isomorphism. In fact it can be taken to be the canonical one
(split). We also have determinant positivity and index zero there.

Thus we do not have to assume a diffeomorphism to the sphere for the count
part of the argument.

The main predicate of this file is `Calibrated` (enriching `CountTwo`).
`calibrated_of_transfer` applies to a topological sphere admitting the count transfer.
`Calibrated.not_diffeomorphic_sphere` gives the smooth obstruction.
-/

set_option autoImplicit false
noncomputable section
namespace Yamabe.CountTransfer

open Manifolds Monopole TorusCap RoundSphere RoundObstruction Clutching

@[expose] public section

/-- The split combined structure on a closed space of a stage. -/
abbrev canonical (s : CountTransfer) (p : Slope) : Bundle (s.filling p) SpinGaugeGroup :=
  (s.rotationBundle p).bundle.push SpinGaugeGroup.split

/-- Certificate of a full count of absolute degree two for
the equation on the new filling of this stage.
This augments DegreeTwoEndpoint with uniqueness at target charge. We state the
absolute count (oriented degree in the full-gauge quotient, up to an
overall sign) as `count? ... = some 2`, i.e. index zero and gauge
positivity as well as numerical absolute degree two.
Use in the context of `Hypotheses`, which also provides compactness and
freeness at this charge (the `EndpointConditions` property). -/
structure Certificate (s : CountTransfer) : Prop extends
    endpoint : DegreeTwoEndpoint (s.orientation .new) (s.rotationBundle .new).bundle (s.equation .new) where
  canonical_good : (s.canonical .new).Regular ⊤
  canonical_rot : (s.canonical .new).rotationBundle = (s.rotationBundle .new).bundle
  canonical_charge : charge (s.orientation .new) (s.canonical .new).adjointGaugeBundle = target
  two (B : Bundle (s.filling .new) SpinGaugeGroup) : B.Regular ⊤ → B.rotationBundle = (s.rotationBundle .new).bundle →
    charge (s.orientation .new) B.adjointGaugeBundle = target →
    (∃ g, B.Gauge (s.canonical .new) ⊤ g) ∧
    Fredholm.count? (s.equation .new) B Set.univ (fun _ => True) = some 2

/-- An unconditional calibrated count of absolute degree two on X.

Certificate and Hypotheses exhibit the new filling X with an equation of absolute degree two
at target charge, all within a calibrated stage linking the two fillings. -/
def Calibrated (X : MeasuredManifold.{0} E4) : Prop :=
  ∃ (s : CountTransfer) (ρ ε : ℝ), s.Hypotheses ρ ε ∧ s.filling .new = X ∧ s.Certificate

end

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
  exact Localization.Seam.ChernWeil.relativeCharge_zero_of_circle (SpinGaugeGroup.split.smooth.comp (coframe_identities.sm_shift p))

private theorem canonical_fits (ho : s.Compatible) (p : Slope) :
    MarkedFillings.Fits (s.glue p) (s.rotationGluing p) ((DiskBundle.framedTangentBundle p).push SpinGaugeGroup.split)
      (s.exteriorBundle.push SpinGaugeGroup.split) (s.canonical p) (SpinGaugeGroup.split ∘ s.capGauge p) := by
  refine ⟨(s.rotationGluing p).push SpinGaugeGroup.split, ⟨(ho.rotation_gluing p).push SpinGaugeGroup.split, ?_⟩,
    rfl, rfl, rfl, rfl⟩
  show (s.rotationGluing p).push (SpinGaugeGroup.rot ∘ SpinGaugeGroup.split) = _
  rw [show SpinGaugeGroup.rot ∘ SpinGaugeGroup.split = id from funext SpinGaugeGroup.rot_split]
  rfl

/-- Consequently the canonical charge depends only on the exterior. -/
private theorem canonical_charge_eq_exterior (ho : s.Compatible) (p : Slope) :
    charge (s.orientation p) (s.canonical p).adjointGaugeBundle =
      MarkedFillings.relativeCharge s.exteriorCollar s.exteriorOrientation threeTorusOrientation (s.exteriorBundle.push SpinGaugeGroup.split) := by
  rw [ho.add_charge (canonical_fits ho p), cap_relativeCharge_eq_zero, add_zero]

private theorem canonical_charge (h : s.Hypotheses ρ ε) :
    charge (s.orientation .new) (s.canonical .new).adjointGaugeBundle = target := by
  rw [canonical_charge_eq_exterior h.compatible .new, ← canonical_charge_eq_exterior h.compatible .old]
  obtain ⟨a⟩ := h.opening
  obtain ⟨B, _, _, _, hB⟩ := a.seed
  simpa only [hB.deck.push] using hB.charge

/-! ## Shortcuts granted by sphere topology -/

section
venue X E4
variable [Boundaryless X] [CompactSpace X]
  {q : Equation X} {B : Bundle X SpinGaugeGroup}

omit [MeasurableSpace X] [BorelSpace X] in
/-- Applying the punctured-framing criterion for gauge positivity. -/
private theorem orientation_preserving_gauges (hs : TopologicalSphere X)
    (hB : B.Regular ⊤) (hq : q.RegularBackground B.rotationBundle)
    {g : X → SpinGaugeGroup} (hg : B.Gauge B ⊤ g) :
    Fredholm.PreservesOrientation q B g := by
  have := hs.nontrivial
  obtain ⟨e⟩ := id hs
  have : SimplyConnectedSpace X :=
    e.toHomotopyEquiv.simplyConnectedSpace_iff.mpr (sphere_simplyConnected (by simp))
  have : LocallyPathConnectedSpace Yamabe.Sphere4 :=
    ChartedSpace.locallyPathConnectedSpace (H := Yamabe.Coord4) (M := _)
  have : LocallyPathConnectedSpace X := e.isOpenEmbedding.locallyPathConnectedSpace
  exact Index.preservesOrientation_of_sectionAction_char hB hq hg
    (Index.GaugeSign.chi_gaugeAutomorphism_eq_one_of_frames (fun x => hs.frame_compl x hB.regularOn) hg)

end

private theorem isomorphic_at_target_charge (ho : s.Compatible)
    (ht : TopologicalSphere (s.filling .new))
    {B C : Bundle (s.filling .new) SpinGaugeGroup} (hB : B.Regular ⊤) (hC : C.Regular ⊤)
    (r : B.rotationBundle = C.rotationBundle)
    (c : charge (s.orientation .new) B.adjointGaugeBundle = charge (s.orientation .new) C.adjointGaugeBundle) :
    ∃ g, B.Gauge C ⊤ g :=
  (ht.classify _ (ho.oriented _) B hB).2 C hC r.symm c.symm

private theorem index_conditions_of_sphere (h : s.Hypotheses ρ ε)
    (ht : TopologicalSphere (s.filling .new)) :
    s.IndexConditions where
  grid B hB _ := (ht.classify _ (h.oriented _) B hB).1
  integral B hB r c S := by
    have hq : (s.equation .new).RegularBackground B.rotationBundle := r.symm ▸ h.filling_equation _
    refine ⟨?_, fun _ hg _ => orientation_preserving_gauges ht hB hq hg⟩
    -- For the index we need only compare with the split structure.
    have hc := (canonical_fits h.compatible .new).closedOK
    obtain ⟨g, hg⟩ := isomorphic_at_target_charge h.compatible ht hB hc.regular_bundle (r.trans hc.rot.symm)
      (c.trans (canonical_charge h).symm)
    rw [Fredholm.index_iso hB hc.regular_bundle (r.trans hc.rot.symm) hq g hg]
    exact Index.index_twist (h.rotationBundle _).regular_bundle (h.filling_equation _)

/-! ## The certificate -/

private theorem certificate_of_count (h : s.Hypotheses ρ ε) (ht : TopologicalSphere (s.filling .new))
    (hw : DegreeTwoEndpoint (s.orientation .new) (s.rotationBundle .new).bundle (s.equation .new)) :
    s.Certificate := by
  have hc := (canonical_fits h.compatible .new).closedOK
  refine ⟨hw, hc.regular_bundle, hc.rot, canonical_charge h, ?_⟩
  intro B hB r c
  refine ⟨isomorphic_at_target_charge h.compatible ht hB hc.regular_bundle (r.trans hc.rot.symm) (c.trans (canonical_charge h).symm),
    (Fredholm.count?_eq_some_iff _).mpr ⟨(index_conditions_of_sphere h ht).integral B hB r c _, ?_⟩⟩
  -- The numerical count two follows on any such bundle by transport
  -- from the particular bundle C counted by the cap argument.
  obtain ⟨C, hC, rC, cC, _, _, h2⟩ := hw.degreeTwo
  obtain ⟨g, hg⟩ := isomorphic_at_target_charge h.compatible ht hB hC (r.trans rC.symm) (c.trans cC.symm)
  exact Eq.trans (Fredholm.count_iso hB hC (r.trans rC.symm)
    (by rw [r]; exact h.filling_equation _) g hg (.univ _) (.univ _)
    (fun _ _ => Iff.rfl)
    (h.endpoint.isolatedLocus B hB r c) (fun _ _ => Iff.rfl)) h2

/-- On a topological sphere as new filling, stage availability implies
a calibrated full count of absolute degree two. -/
public theorem calibrated_of_transfer (X : MeasuredManifold.{0} E4) (ht : TopologicalSphere X)
    (H : AdmitsTransfer X) :
    Calibrated X := by
  have aux : ∀ (s : CountTransfer) (ρ ε : ℝ), s.Hypotheses ρ ε → s.filling .new = X → s.IndexConditions := by
    rintro s ρ ε h rfl
    exact index_conditions_of_sphere h ht
  obtain ⟨s, ρ, ε, rfl, h, hw⟩ := count_two X ht H aux
  exact ⟨s, ρ, ε, h, rfl, certificate_of_count h ht hw⟩

/-- The calibrated count obstructs smooth sphericity. -/
public theorem Calibrated.not_diffeomorphic_sphere {X : MeasuredManifold.{0} E4} (h : Calibrated X) :
    ¬ DiffeomorphicSphere X := by
  obtain ⟨s, _, _, _, rfl, hc⟩ := h
  exact fun hs => not_degreeTwoEndpoint_of_diffeomorphicSphere hs hc.endpoint

end Yamabe.CountTransfer

end

end OAI
