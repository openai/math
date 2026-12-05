module

public import OAI.Yamabe.Surgery.ToricCorner.FormsCholesky
public import OAI.Yamabe.Surgery.ProductGeometry.SurfaceCollar
public import OAI.Yamabe.Surgery.ToricCorner.FormsCalibration
public import OAI.Yamabe.Surgery.ToricCorner.ShearStatic
public import OAI.Yamabe.Surgery.ToricCorner.ExceptionalPair
import OAI.Yamabe.Surgery.CoframePairIdentities
import OAI.Yamabe.Manifolds.Space.Basic

namespace OAI

/-! Scalar identities for toric data split along the axes. -/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace Yamabe.Surgery.ProductGeometry.DiagonalCoframe

open ToricCorner Filter Topology
open scoped Matrix

section
variable (U0 U1 V0 V1 : ℝ → ℝ)

def diag (p : Vec) : MetricCoefficients :=
  MetricCoefficients.pack !![U0 (p 0),0;0,U1 (p 1)] (V0 (p 0)+V1 (p 1))

end

section
variable {U0 U1 V0 V1 : ℝ → ℝ} {p : Vec}

theorem det : (diag U0 U1 V0 V1 p).matrix.det = U0 (p 0) * U1 (p 1) := by
  simp [diag, MetricCoefficients.pack_matrix, Matrix.det_fin_two]

theorem m : (diag U0 U1 V0 V1 p).secondScale = Real.sqrt (U1 (p 1)) := rfl

theorem c : (diag U0 U1 V0 V1 p).shearCoefficient = 0 := by
  simp [diag, MetricCoefficients.shearCoefficient, MetricCoefficients.pack_matrix]

theorem l (h0 : 0 < U0 (p 0)) (h1 : 0 < U1 (p 1)) :
    (diag U0 U1 V0 V1 p).firstScale = Real.sqrt (U0 (p 0)) := by
  rw [MetricCoefficients.firstScale, det, m, Real.sqrt_mul h0.le]
  field_simp

theorem logWeight (h0 : 0 < U0 (p 0)) (h1 : 0 < U1 (p 1)) :
    (diag U0 U1 V0 V1 p).logWeight =
      (V0 (p 0) + Real.log (U0 (p 0))/2) + (V1 (p 1) + Real.log (U1 (p 1))/2) := by
  rw [MetricCoefficients.logWeight, det, Real.log_mul h0.ne' h1.ne']
  simp only [diag, MetricCoefficients.pack]; ring

theorem weight (h0 : 0 < U0 (p 0)) (h1 : 0 < U1 (p 1)) :
    (diag U0 U1 V0 V1 p).weight =
      Real.exp (V0 (p 0)) * Real.sqrt (U0 (p 0)) *
        (Real.exp (V1 (p 1)) * Real.sqrt (U1 (p 1))) := by
  rw [MetricCoefficients.weight, logWeight h0 h1, ← Real.log_sqrt h0.le, ← Real.log_sqrt h1.le]
  simp [Real.exp_add, Real.exp_log (Real.sqrt_pos.2 h0), Real.exp_log (Real.sqrt_pos.2 h1)]

theorem grad_split {f g : ℝ → ℝ} {a b : ℝ}
    (hf : HasDerivAt f a (p 0)) (hg : HasDerivAt g b (p 1)) :
    grad2 (fun x => f (x 0)+g (x 1)) p = ![a,b] := by
  have h := (hf.hasFDerivAt.comp (f := fun x : Vec => x 0) p (hasFDerivAt_apply 0 p)).fun_add
    (hg.hasFDerivAt.comp (f := fun x : Vec => x 1) p (hasFDerivAt_apply 1 p))
  funext i
  unfold grad2
  simp only [Function.comp_def] at h
  rw [h.fderiv]
  fin_cases i <;> simp

theorem defect (hf : HasDerivAt V0 (p 0 * U0 (p 0)) (p 0))
    (hg : HasDerivAt V1 (p 1 * U1 (p 1)) (p 1)) :
    defectVec (diag U0 U1 V0 V1) p = 0 := by
  simp only [defectVec, diag, MetricCoefficients.pack_matrix]
  simp only [MetricCoefficients.pack]
  rw [grad_split hf hg]
  funext i
  fin_cases i <;> simp [dotProduct, Fin.sum_univ_two, mul_comm]

theorem curl (hf : DifferentiableAt ℝ U0 (p 0))
    (hg : DifferentiableAt ℝ U1 (p 1)) :
    curlVec (diag U0 U1 V0 V1) p = 0 := by
  have hz : grad2 (fun _ => 0) p = 0 := by funext i; simp [grad2]
  funext i
  fin_cases i
  · have h := grad_split (p := p) hf.hasDerivAt (hasDerivAt_const (p 1) (0 : ℝ))
    simp only [add_zero] at h
    change grad2 (fun _ => 0) p 0 - grad2 (fun x => U0 (x 0)) p 1 = 0
    rw [hz, h]; simp
  · have h := grad_split (p := p) (hasDerivAt_const (p 0) (0 : ℝ)) hg.hasDerivAt
    simp only [zero_add] at h
    change grad2 (fun x => U1 (x 1)) p 0 - grad2 (fun _ => 0) p 1 = 0
    rw [hz, h]; simp

private theorem slope1 {U V : ℝ → ℝ} {x : ℝ}
    (hU : DifferentiableAt ℝ U x) (hpos : 0 < U x)
    (hV : HasDerivAt V (x * U x) x) :
    HasDerivAt (fun y => V y + Real.log (U y)/2)
      (x * U x + deriv U x/(2*U x)) x := by
  rw [show deriv U x/(2*U x)=deriv U x/U x/2 by ring]
  exact hV.add ((hU.hasDerivAt.log hpos.ne').div_const 2)

theorem slope (hf : DifferentiableAt ℝ U0 (p 0)) (hg : DifferentiableAt ℝ U1 (p 1))
    (h0 : 0 < U0 (p 0)) (h1 : 0 < U1 (p 1))
    (hv0 : HasDerivAt V0 (p 0 * U0 (p 0)) (p 0))
    (hv1 : HasDerivAt V1 (p 1 * U1 (p 1)) (p 1)) :
    grad2 (fun z => (diag U0 U1 V0 V1 z).logWeight) p =
      ![p 0 * U0 (p 0) + deriv U0 (p 0)/(2*U0 (p 0)),
        p 1 * U1 (p 1) + deriv U1 (p 1)/(2*U1 (p 1))] := by
  refine Eq.trans (grad2_congr ?_) (grad_split (p := p) (slope1 hf h0 hv0) (slope1 hg h1 hv1))
  filter_upwards [(continuous_apply 0).continuousAt.eventually
      (hf.continuousAt.eventually (lt_mem_nhds h0)),
    (continuous_apply 1).continuousAt.eventually
      (hg.continuousAt.eventually (lt_mem_nhds h1))]
    with z hz0 hz1
  exact logWeight hz0 hz1

end
end Yamabe.Surgery.ProductGeometry.DiagonalCoframe

end
end
end OAI

namespace OAI

/-!
The diagonal toric profile is a product of surface profiles.

Work entirely pointwise, using the first-order identities of the two
profiles. In particular both curl terms and both momentum defects
vanish; this yields equality of the *full* recipes, not just metrics.
-/

set_option autoImplicit false

namespace Yamabe.Surgery.ProductGeometry.SurfaceCoframes

open Manifolds ToricCorner DiagonalCoframe Filter Topology
open scoped Matrix

local notation "B" => ℝ × ℝ
local notation "pr₀" => ContinuousLinearMap.fst ℝ (B) (B)
local notation "pr₁" => ContinuousLinearMap.snd ℝ (B) (B)

section
variable {U0 U1 V0 V1 : ℝ → ℝ} {p : Vec}
    (h0 : Profile.Valid U0 V0 (p 0)) (h1 : Profile.Valid U1 V1 (p 1))
local notation "g" => diag U0 U1 V0 V1
include h0 h1

private theorem frame0 :
    (g p).firstForm = Alternating.pull pr₀ (Profile.frame U0 (p 0)) := by
  rw [MetricCoefficients.firstForm, c, l h0.pos h1.pos, Profile.frame]
  simp [dp₀, dt₀, pull_complexPair]

omit h0 h1 in
private theorem frame1 :
    (g p).secondForm = Alternating.pull pr₁ (Profile.frame U1 (p 1)) := by
  rw [MetricCoefficients.secondForm, c, m, Profile.frame]
  simp [dp₁, dt₁, pull_complexPair]

private theorem sl :
    pform (slopeVec g p) =
    Alternating.pull pr₀ (Profile.logSlope U0 (p 0) • Cyl.dp) +
      Alternating.pull pr₁ (Profile.logSlope U1 (p 1) • Cyl.dp) := by
  have d0 := h0.saU.contDiffAt.differentiableAt (by simp)
  have d1 := h1.saU.contDiffAt.differentiableAt (by simp)
  rw [slopeVec, slope d0 d1 h0.pos h1.pos h0.deriv.self_of_nhds h1.deriv.self_of_nhds]
  simp [pform, dp₀, dp₁, Profile.logSlope]

private theorem piece :
    (g p).nPiece (defectVec g p) (curlVec g p) = 0 := by
  have d0 := h0.saU.contDiffAt.differentiableAt (by simp)
  have d1 := h1.saU.contDiffAt.differentiableAt (by simp)
  rw [defect h0.deriv.self_of_nhds h1.deriv.self_of_nhds, curl d0 d1]
  simp [MetricCoefficients.nPiece, pform, MetricCoefficients.curlPiece]

private theorem match_diag :
    signedCalibration g p = SurfaceCalibration.prod (profile U0 V0 (p 0)) (profile U1 V1 (p 1)) := by
  simp only [signedCalibration]
  rw [frame0 h0 h1, frame1, sl h0 h1, piece h0 h1, weight h0.pos h1.pos]
  simp [SurfaceCalibration.prod, profile, Profile.q, SurfaceCalibration.pull_ofFrame, SurfaceCalibration.pair_ofFrame]

end

end Yamabe.Surgery.ProductGeometry.SurfaceCoframes

namespace Yamabe.Surgery.ProductGeometry

open Manifolds ToricCorner DiagonalCoframe SurfaceCoframes Filter Topology
open scoped Matrix

public theorem weave_profile {U0 V0 U1 V1 : ℝ → ℝ} {p : ToricCorner.Vec} {f : ToricCorner.Vec → ToricCorner.MetricCoefficients}
    (h0 : Profile.Valid U0 V0 (p 0)) (h1 : Profile.Valid U1 V1 (p 1))
    (he : f =ᶠ[𝓝 p] (fun z =>
      ToricCorner.MetricCoefficients.pack !![U0 (z 0),0;0,U1 (z 1)] (V0 (z 0)+V1 (z 1)))) :
    ToricCorner.signedCalibration f p = SurfaceCalibration.prod (profile U0 V0 (p 0)) (profile U1 V1 (p 1)) :=
  (signedCalibration_congr he).trans (match_diag h0 h1)

public theorem weave_plain {a : ToricCorner.Seam} {s : ℝ} {p : ToricCorner.Vec}
    (hs : 0 < s) (hp : 0 < p 1) (ha : a.amt = 0) :
    ToricCorner.signedCalibration (a.plain s) p = SurfaceCalibration.prod (pinchedCollar s (p 0)) (cusp (p 1)) :=
  by
    have hg : a.plain s = diag (ToricCorner.ExceptionalProfile.U s) (hyperU 0) (ToricCorner.ExceptionalProfile.V s) (hyperV 0) := by
      funext z
      simp [Seam.plain, ha, diag, hyperU_zero, hyperV_zero]
    have h : 0 < (p 1)^2 + (0:ℝ)^2 := by positivity
    rw [hg, match_diag (pinchedCollar_ok hs) (hyper_ok h), profile_hyper h]
    rfl

public theorem weave_pairPin {s : ℝ} {p : ToricCorner.Vec} (hs : 0 < s) :
    ToricCorner.signedCalibration (ToricCorner.pairPinchedCollar s) p = SurfaceCalibration.prod (pinchedCollar s (p 0)) (pinchedCollar s (p 1)) :=
  match_diag (pinchedCollar_ok hs) (pinchedCollar_ok hs)

end Yamabe.Surgery.ProductGeometry

end OAI
