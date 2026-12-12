module
public import OAI.Yamabe.TorusCap.Boundary.CollarEquations
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.TorusCap.Cigar.TransmissionData
public import OAI.Yamabe.TorusCap.Cigar.TransmissionInterior
import OAI.Yamabe.TorusCap.Boundary.ProblemAbstract
import Mathlib.Analysis.Calculus.FDeriv.Affine
import OAI.Yamabe.Gauge.FredholmAugmentation
import OAI.Yamabe.Manifolds.Bundle.SobolevConfigs
import OAI.Yamabe.Gauge.FramedTrace
import OAI.Yamabe.Manifolds.Bundle.GaugeIsomorphisms
import OAI.Yamabe.Gauge.SobolevEquation
import OAI.Yamabe.TorusCap.DiskBundle.SpinSolution
import OAI.Yamabe.TorusCap.Boundary.CollarStandardEquation
import OAI.Yamabe.TorusCap.CollarGauge.GaugeProblemValidity
import OAI.Yamabe.TorusCap.Cigar.TransmissionField
import OAI.Yamabe.TorusCap.Cigar.KernelIdentities
import OAI.Yamabe.Boundary.DirichletLaplacian

/-!
# The concrete inputs to the abstract boundary problem bridge

Use the model at any smooth reference connection. Its suitability uses:

* Gauge equation and orbit linearizations equal to model ones modulo
  compact operators;
* Dirichlet isomorphism onto the divergence/trace target;
* Combined augmented model boundary problem Fredholm property for every admissible
  tangential row.

At the cigar solution and matching reference connection, use exact
versions of the linearization identities; the cigar model boundary problem is
bijective for the cap incoming row.
-/

namespace OAI

noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 8

namespace Yamabe.TorusCap.Boundary.BoundaryProblem

open Yamabe.Manifolds Yamabe.Gauge Yamabe.Monopole
open Collar
open scoped ContDiff

section piece

sobModels M E
include E
variable [CompactSpace M]
variable {s : Tube M Tor3} {B : FramedBundle M Tor3 SpinGaugeGroup} {q : Equation M}
variable [Fact (B.bundle.Regular ⊤)]
variable {A : Connection M AdjointGaugeGroup}

variable (s B q A) in
private abbrev model : LinearizedModel (collarProblem s B q) where
  Z := B.bundle.gaugeAlgebraBundle.SobolevSections gaugeOrder
  d := Principal B.bundle q.solderForm A gaugeOrder
  t := TangentialTrace.coeTrace.symm.toContinuousLinearMap ∘L variationTrace s B (gaugeOrder+1)
  v := Row B.bundle q.solderForm A gaugeOrder
  l := sobolevOrbitDerivative B.bundle A (gaugeOrder+1)

private lemma model_sound (h : CollarCompatible s B q)
    (hA : B.bundle.adjointGaugeBundle.SmoothConnection ⊤ A)
    (hd : Function.Bijective
      ((Row B.bundle q.solderForm A gaugeOrder ∘L sobolevOrbitDerivative B.bundle A (gaugeOrder+1)).prod (lieTrace s B (gaugeOrder+2)))) :
    (model s B q A).ModelsLinearization where
  tr_eq x :=
    (TangentialTrace.coeTrace.symm.hasFDerivAt.comp x (configurationTrace s B (gaugeOrder+1)).hasFDerivAt).fderiv
  cmp_velocity x := (near_principalPair hA h.validEquation x).gauge
  cmp_deriv x := (near_principalPair hA h.validEquation x).eqn
  dir := by
    have e : (collarProblem s B q).gaugeTrace.dLie = lieTrace s B (gaugeOrder+2) :=
      dLie_gaugeTrace h.tube h.bundle _
    rw [e]
    exact hd

end piece

section matching

variable {p : Slope} {t : TorusAngles}

/-- Exact comparison at the cap reference solution. -/
private lemma acyclic
    (h : CollarCompatible (DiskBundle.tube p) (DiskBundle.framedSpinBundle p t) (DiskBundle.equation p))
    (hA : (DiskBundle.framedSpinBundle p t).bundle.adjointGaugeBundle.SmoothConnection ⊤ (DiskBundle.referenceConnection t))
    (hs : (model (DiskBundle.tube p) (DiskBundle.framedSpinBundle p t) (DiskBundle.equation p) (DiskBundle.referenceConnection t)).ModelsLinearization)
    (ha : let m := model (DiskBundle.tube p) (DiskBundle.framedSpinBundle p t) (DiskBundle.equation p) (DiskBundle.referenceConnection t)
          Function.Bijective (m.aug.prod (Cigar.proj t ∘L m.t))) :
    Cigar.AcyclicAtReference t (Cigar.capInteriorProblem p t) (Cigar.capField t) := by
  let m := model (DiskBundle.tube p) (DiskBundle.framedSpinBundle p t) (DiskBundle.equation p) (DiskBundle.referenceConnection t)
  let i := Cigar.capInteriorProblem p t
  let x : i.Configurations := Cigar.capField t
  have hx : configuration x = Configuration.pair (DiskBundle.referenceConnection t) 0 :=
    Cigar.cfg_capField t
  have hl := (sobolevOrbitDerivative_eq_velocity hA hx).symm
  have hd : fderiv ℝ i.equation x = m.d := by
    refine fderiv_Q_eq_Principal _ gaugeOrder h.validEquation hA ?_ ?_ x hx
    · change (DiskBundle.equation p).rotationConnection = (DiskBundle.equation p).solderForm.leviCivita (1 : Bundle DiskBundle SpinGaugeGroup).rotationBundle
      rw [Bundle.rotationBundle_one, DiskBundle.equation_ordinary]
      rfl
    · intro y
      rw [DiskBundle.equation_rx, (Spinor.hasFDerivAt_moment 0).fderiv, map_zero, smul_zero]
  have hr : ContDiff ℝ ∞ (Cigar.capRow t) :=
    (Cigar.proj t).contDiff.comp (contDiff_id.sub contDiff_const)
  have he (z) : fderiv ℝ (Cigar.capRow t) z = Cigar.proj t := by
    unfold Cigar.capRow
    simp only [map_sub, fderiv_sub_const, ContinuousLinearMap.fderiv]
  have both := hs.acyclic (collarProblem_good h) hr hl hd (by rw [he]; exact ha)
  exact ⟨{
    W := m.Z
    r := m.v
    dir := both.1
    aug := both.2
  }⟩

end matching

variable {L X : MeasuredManifold.{0} (Rn 4)} [HasBoundaryCharts L ⊤] [CompactSpace L] [ConnectedSpace L]
  [Boundaryless X] [CompactSpace X] [ConnectedSpace X]
variable {p : Slope} {t : TorusAngles} {qL : Equation L} {q : Equation X}
variable {g : Glue L DiskBundle X Tor3} {b : BundleGluing L DiskBundle X Tor3 SpinGaugeGroup}
variable [Fact (b.left.bundle.Regular ⊤)]

omit [ConnectedSpace X.carrier] in
public theorem boundary_validity
    (hg : GluingCompatible g b q) (hl : leftEq g b.rotationBundle q = qL)
    (hr : rightEq g b.rotationBundle q = DiskBundle.equation p)
    (htube : g.rightTube = DiskBundle.tube p) (hb : b.right = DiskBundle.framedSpinBundle p t)
    (ht : DiagonalTorus.gauge t.diag ^ p.multiplicity = GaugeGroup.z) :
    (collarProblem g.leftTube b.left qL).IsEquivariantProblem ∧
    (Cigar.capInteriorProblem p t).IsEquivariantProblem ∧
    (∀ τ, (collarProblem g.leftTube b.left qL).Elliptic (ChamberDegree.incoming τ)) ∧
    ((collarProblem g.leftTube b.left qL).prod (Cigar.capInteriorProblem p t)).Elliptic
      ((ChamberDegree.incoming t).prod (Cigar.incoming t)) ∧
    Cigar.AcyclicAtReference t (Cigar.capInteriorProblem p t) (Cigar.capField t) := by
  let al := (referenceConfig b.left.bundle).A
  have hal : b.left.bundle.adjointGaugeBundle.SmoothConnection ⊤ al := (xSm_referenceConfig b.left.bundle).A
  have har : (DiskBundle.framedSpinBundle p t).bundle.adjointGaugeBundle.SmoothConnection ⊤ (DiskBundle.referenceConnection t) := (DiskBundle.xSm_referenceConfiguration t).A

  -- Dirichlet isomorphisms apply on both sides of the cut.
  have rl := hg.left
  have rr := hg.right
  rw [hl] at rl
  rw [hr, htube, hb] at rr
  have sl := model_sound rl hal (by
    rw [← hl]
    exact Boundary.Dirichlet.row_orb_bijective_left gaugeOrder hg hal)
  have sr := model_sound rr har (by
    rw [← htube, ← hb, ← hr]
    exact Boundary.Dirichlet.row_orb_bijective_right gaugeOrder hg (by rw [hb]; exact har))

  have both := Cigar.Kernel.sector_bvp (L := L) (X := X) hg hl hr htube hb ht hal
  have ell (τ : TorusAngles) :=
    LinearizedModel.joint_elliptic (u := ChamberDegree.incoming τ) (u' := Cigar.incoming τ)
      sl sr (collarProblem_good rl) (collarProblem_good rr)
      (both.1 τ) (Cigar.proj τ) (Cigar.proj_incl τ)
  exact ⟨collarProblem_good rl, collarProblem_good rr, fun τ => (ell τ).1, (ell t).2,
    acyclic rr har sr both.2⟩

end Yamabe.TorusCap.Boundary.BoundaryProblem

end
end OAI
