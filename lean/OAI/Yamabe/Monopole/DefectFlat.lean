module

public import OAI.Yamabe.Monopole.FrameCoefficients
public import OAI.Yamabe.Monopole.DefectFrame
public import OAI.Yamabe.Monopole.AlmostKahlerValidDef
import OAI.Yamabe.Monopole.EquationRegular
import OAI.Yamabe.Manifolds.Bundle.VectorSections
import OAI.Yamabe.Manifolds.Bundle.CombinedCurvature
import OAI.Yamabe.Manifolds.Bundle.FormCurvature
import OAI.Yamabe.Manifolds.Bundle.CovariantExterior
import OAI.Yamabe.Monopole.AlmostKahlerValid
import OAI.Yamabe.Manifolds.ChartCalculus
import OAI.Yamabe.Manifolds.Bundle.Projections
import OAI.Yamabe.Manifolds.Bundle.AlternatingBundle
import OAI.Yamabe.Manifolds.Alternating.LowDegree

namespace OAI

/-!
Frame computation after bundle trivialization. Covariant square on z.v
supplies the required exterior derivative of nabla z.v in terms of the
combined curvature.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

@[expose] public noncomputable section
namespace Yamabe.Monopole.Defect.PointwiseIdentity
open Manifolds
open scoped NormedInstances
open Complex (I)

open Set

variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]

def spinGrad (q : Equation X) (z : Configuration X) : Form X Spinor 1 :=
  fun x => Alternating.of1 (q.nabla 1 z.A z.v x)

def flat (H : ℝ) (a : X → TwistedAlmostKahler E) (q : Equation X) (z : Configuration X)
    (α : Form X ℝ 1) : Frame X where
  e := q.solderForm
  α := α
  h x := H * (a x).q
  N := TwistedAlmostKahler.weighted q.solderForm α (fun x => (a x).q)
  A := z.A
  G := (1 : Bundle X SpinGaugeGroup).adjointGaugeBundle.curvature z.A
  v := z.v
  U := spinGrad q z

variable {q : Equation X} {z : Configuration X} {x : X}

local notation "B" => (1 : Bundle X SpinGaugeGroup)

/-- twisted almost-Kähler potential and curvature have half-spin form. -/
structure Half (q : Equation X) (α : Form X ℝ 1) (x : X) : Prop where
  pot (p : E) : (q.rotationConnection x p).1 = halfSpin ((α x).to1 p)
  curv (p p' : E) :
    ((B).rotationBundle.curvature q.rotationConnection x ![p,p']).1 = halfSpin (TwistedAlmostKahler.omega (q.solderForm x) ![p,p'])

variable [FiniteDimensional ℝ E] [RegularModel X ⊤]

section
variable (hq : (1 : Bundle X SpinGaugeGroup).rotationBundle.SmoothConnectionAt ⊤ q.rotationConnection x) (hz : (1 : Bundle X SpinGaugeGroup).SmoothConfigAt ⊤ z x)
include hq hz

omit [FiniteDimensional ℝ E] in
lemma spinGrad_smooth : FormAt (spinGrad q z) x := by
  have hu := Equation.vw_nablaW (q := q) (v := z.v) (mem_univ _) uniqueDiffOnLeaves_univ (Bundle.regular_one _) hq hz.1
    (by simpa using hz.2)
  rw [Bundle.positiveSpinors_one] at hu
  exact hu.alternatingTensors_of1

omit [FiniteDimensional ℝ E] in
lemma spinGrad_dr (p p' : E) :
    exteriorDerivative (spinGrad q z) x ![p,p'] +
      (repConn q z x p ((spinGrad q z x).to1 p') -
       repConn q z x p' ((spinGrad q z x).to1 p)) =
    SpinGaugeGroup.pos.dLie
      ((B).rotationBundle.curvature q.rotationConnection x ![p,p'], (B).adjointGaugeBundle.curvature z.A x ![p,p'])
      (z.v x) := by
  have hx := mem_univ x
  have hα : (B).rotationBundle.SmoothConnectionWithin 1 q.rotationConnection univ x := hq.of_le le_top
  have hA : (B).adjointGaugeBundle.SmoothConnectionWithin 1 z.A univ x := hz.1.of_le le_top
  have hC := hα.joinConn hA hx uniqueDiffOnLeaves_univ (Bundle.regular_one x)
  calc
    _ = (B).positiveSpinors.covariantExteriorWithin (repConn q z) (spinGrad q z) univ x ![p,p'] := by
      rw [Bundle.positiveSpinors_one, Bundle.covariantExteriorWithin_trivial, Alternating.castDegree_rfl,
        ContinuousAlternatingMap.add_apply, Alternating.wedge_one_one]
      rfl
    _ = ((B).push SpinGaugeGroup.pos).curvatureWithin (Connection.push SpinGaugeGroup.pos (joinConn q.rotationConnection z.A))
        univ x ![p,p'] (z.v x) :=
      Bundle.covariantExteriorWithin_covariantDerivativeWithin hx uniqueDiffOnLeaves_univ ((Bundle.regular_one x).push SpinGaugeGroup.pos)
        (hC.push SpinGaugeGroup.pos hx uniqueDiffOnLeaves_univ (Bundle.regular_one x)) (hz.2.of_le le_top) _
    _ = _ := by
      rw [Bundle.curvatureWithin_push SpinGaugeGroup.pos hx uniqueDiffOnLeaves_univ (Bundle.regular_one x) hC,
        Bundle.curvatureWithin_joinConn hx uniqueDiffOnLeaves_univ (Bundle.regular_one x) hα hA]
      rfl

omit [FiniteDimensional ℝ E] in
lemma flat_rot (α : Form X ℝ 1) (hh : Half q α x) (H : ℝ) (a : X → TwistedAlmostKahler E)
    (p p' : E) :
    let f := flat H a q z α
    f.R x p p' (f.v x) = exteriorDerivative f.U x ![p,p'] +
      (f.D x p (f.u x p') - f.D x p' (f.u x p)) := by
  have h := spinGrad_dr hq hz p p'
  rw [dLie_pos_half, repConn_eq (hh.pot p), repConn_eq (hh.pot p')] at h
  · exact h.symm
  · exact hh.curv p p'

end

omit [FiniteDimensional ℝ E] in
lemma flat_good {o : Orientation X} {m : Riemannian X} {α : Form X ℝ 1}
    {a : X → TwistedAlmostKahler E}
    (hq : (B).rotationBundle.SmoothConnectionAt ⊤ q.rotationConnection x) (hz : (B).SmoothConfigAt ⊤ z x)
    (hp : TwistedAlmostKahler.Presents o m a q.solderForm α x) (hh : Half q α x) (H : ℝ) :
    (flat H a q z α).FrameIdentitiesAt x where
  inv := hp.now.inv
  sw := hp.va_omega
  sh := hp.va_beta.smul ((smoothAt_const (y := H)).mul hp.q)
  sv := by
    have hv := hz.2
    rw [Bundle.positiveSpinors_one] at hv
    exact hv
  su := spinGrad_smooth hq hz
  dw := hp.dr_omega
  dh := hp.dr_beta H
  nab p := by
    change q.nabla 1 z.A z.v x p = _
    rw [nab_flat, repConn_eq (hh.pot p)]
    rfl
  curv := flat_rot hq hz α hh H a

end Yamabe.Monopole.Defect.PointwiseIdentity

end

end OAI
