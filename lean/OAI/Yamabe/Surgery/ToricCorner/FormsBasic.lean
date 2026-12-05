module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace OAI

/-!
We encode toric geometry with a positive definite matrix U in p-coordinates and
a real scalar v. The metric and calibration weight are

    dpᵀ U dp + dθᵀ U⁻¹ dθ
    weight = exp v * √det U

Angles have the same convention as momenta (e.g., torus periods 1). This module
defines coordinates and scalar quantities P, Q, R measuring first derivatives.
-/
@[expose] public section

noncomputable section
open scoped Matrix
namespace Yamabe.Surgery.ToricCorner

abbrev Vec := Fin 2 → ℝ
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

/-- Toric geometry at a point. First projection: entries of U; second projection: v.
We use function type rather than Matrix for first projection, avoiding norm-instance ambiguity. -/
abbrev MetricCoefficients := (Fin 2 → Fin 2 → ℝ) × ℝ

namespace MetricCoefficients

def pack (U : Mat) (v : ℝ) : MetricCoefficients := ((fun i j => U i j), v)
def matrix (d : MetricCoefficients) : Mat := Matrix.of d.1

def IsPositive (d : MetricCoefficients) : Prop := d.matrix.PosDef

def logWeight (d : MetricCoefficients) : ℝ := d.2 + Real.log d.matrix.det / 2
def weight (d : MetricCoefficients) : ℝ := Real.exp d.logWeight

/-- Pointwise pullback; A is Jacobian p_new → p_old. -/
def pull (d : MetricCoefficients) (A : Mat) : MetricCoefficients :=
    pack (Aᵀ * d.matrix * A) (d.2 - Real.log A.det)

/-- Momentum tangent squared norm. -/
def momentumNormSq (d : MetricCoefficients) (x : Vec) : ℝ := x ⬝ᵥ (d.matrix *ᵥ x)

/-- Angular tangent (or momentum cotangent) norm. -/
def angularNorm (d : MetricCoefficients) (x : Vec) : ℝ := Real.sqrt (x ⬝ᵥ (d.matrix⁻¹ *ᵥ x))

end MetricCoefficients

def grad2 (f : Vec → ℝ) (x : Vec) : Vec :=
  fun i => fderiv ℝ f x (Pi.single i 1)

def pullCoord (A : Mat) (f : Vec → MetricCoefficients) (x : Vec) : MetricCoefficients :=
  (f (A *ᵥ x)).pull A

def curlVec (f : Vec → MetricCoefficients) (x : Vec) : Vec :=
  fun i => grad2 (fun y => (f y).1 i 1) x 0 - grad2 (fun y => (f y).1 i 0) x 1

def defectVec (f : Vec → MetricCoefficients) (x : Vec) : Vec :=
  grad2 (fun y => (f y).2) x - (f x).matrix *ᵥ x

/-- (1,2) torsion is controlled by P; (2,1) torsion by P and Q. -/
def normalizedCurl (f : Vec → MetricCoefficients) (x : Vec) : ℝ :=
  (f x).angularNorm (curlVec f x) / Real.sqrt (f x).matrix.det

def defectNorm (f : Vec → MetricCoefficients) (x : Vec) : ℝ :=
  (f x).angularNorm (defectVec f x)

/-- Gradient length of log weight. Name gR to avoid parameter R. -/
def logWeightGradientNorm (f : Vec → MetricCoefficients) (x : Vec) : ℝ :=
  (f x).angularNorm (grad2 (fun y => (f y).logWeight) x)

end Yamabe.Surgery.ToricCorner

end

end

end OAI
