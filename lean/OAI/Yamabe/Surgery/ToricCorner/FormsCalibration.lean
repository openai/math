module

public import OAI.Yamabe.Surgery.ToricCorner.FormsFrame
public import OAI.Yamabe.Surgery.CalibrationData

namespace OAI

/-!
Raw signed calibration tensor over momentum-angle coordinates.

Frame `e`,`f` chosen by lower-triangular Cholesky (matching shear collars).
We express torsion via special unnormalized coframe
ζ = U dp + i dθ = Lᵀ[e;f], so q · β = exp(v) ζ₀ ⋏ ζ₁.
Then `defectVec` absorbs the connection into the scalar,
and non-closedness of ζ is measured just by `curlVec`.
-/

@[expose] public section

noncomputable section
open scoped Matrix
namespace Yamabe.Surgery.ToricCorner

open Manifolds

def pform (p : Vec) : Alternating CornerTangent ℝ 1 := p 0 • dp₀ + p 1 • dp₁

def MetricCoefficients.z0 (d : MetricCoefficients) : Alternating CornerTangent ℂ 1 :=
    complexPair (pform (d.1 0)) dt₀
def MetricCoefficients.z1 (d : MetricCoefficients) : Alternating CornerTangent ℂ 1 :=
    complexPair (pform (d.1 1)) dt₁

def MetricCoefficients.curlPiece (d : MetricCoefficients) (b : Vec) : Alternating CornerTangent ℂ 3 :=
  (Real.sqrt d.matrix.det)⁻¹ • ((dp₀ ⋏ᵣ dp₁) ⋏ᵣ (b 0 • d.z1 - b 1 • d.z0))

def MetricCoefficients.nPiece (d : MetricCoefficients) (a b : Vec) : Alternating CornerTangent ℂ 3 :=
  (pform a ⋏ᵣ (d.firstForm ⋏ᵢ d.secondForm)) + d.curlPiece b

def slopeVec (f : Vec → MetricCoefficients) : Vec → Vec :=
  grad2 (fun p => (f p).logWeight)

def signedCalibration (f : Vec → MetricCoefficients) (p : Vec) : SignedCalibration CornerTangent :=
  let d := f p
  SignedCalibration.ofFrame d.firstForm d.secondForm d.weight (pform (slopeVec f p))
    (d.nPiece (defectVec f p) (curlVec f p))

theorem signedCalibration_q (f : Vec → MetricCoefficients) (p : Vec) :
    (signedCalibration f p).weight = (f p).weight := rfl

open Filter Topology

theorem signedCalibration_congr {f g : Vec → MetricCoefficients} {p : Vec} (h : f =ᶠ[𝓝 p] g) :
    signedCalibration f p = signedCalibration g p := by
  have hs : slopeVec f p = slopeVec g p :=
    grad2_congr (h.mono (fun _ hy => congrArg MetricCoefficients.logWeight hy))
  unfold signedCalibration
  rw [hs, h.eq_of_nhds, defectVec_congr h, curlVec_congr h]

end Yamabe.Surgery.ToricCorner

end

end

end OAI
