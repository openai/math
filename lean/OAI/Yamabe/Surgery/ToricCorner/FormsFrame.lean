module

public import OAI.Yamabe.Surgery.ToricCorner.FormsCholesky
public import OAI.Yamabe.Surgery.ProductGeometry.SurfaceCylinder
public import OAI.Yamabe.Surgery.CoframeWedge

namespace OAI

/-!
Pointwise momentum-angle coframes for the toric corners.
-/

@[expose] public section

noncomputable section
open scoped Matrix
namespace Yamabe.Surgery.ToricCorner

open Manifolds ProductGeometry

abbrev CornerTangent := (ℝ × ℝ) × (ℝ × ℝ)

def momentum (x : Cyl × Cyl) : Vec := ![x.1.1, x.2.1]
def momentumComponent (v : CornerTangent) : Vec := ![v.1.1, v.2.1]
def angularComponent (v : CornerTangent) : Vec := ![v.1.2, v.2.2]

def dp₀ : Alternating CornerTangent ℝ 1 := Alternating.pull (ContinuousLinearMap.fst ℝ _ _) Cyl.dp
def dp₁ : Alternating CornerTangent ℝ 1 := Alternating.pull (ContinuousLinearMap.snd ℝ _ _) Cyl.dp
def dt₀ : Alternating CornerTangent ℝ 1 := Alternating.pull (ContinuousLinearMap.fst ℝ _ _) Cyl.dt
def dt₁ : Alternating CornerTangent ℝ 1 := Alternating.pull (ContinuousLinearMap.snd ℝ _ _) Cyl.dt

def MetricCoefficients.firstForm (d : MetricCoefficients) : Alternating CornerTangent ℂ 1 :=
  complexPair (d.firstScale • dp₀) (d.firstScale⁻¹ • (dt₀ - d.shearCoefficient • dt₁))

def MetricCoefficients.secondForm (d : MetricCoefficients) : Alternating CornerTangent ℂ 1 :=
  complexPair (d.secondScale • (dp₁ + d.shearCoefficient • dp₀)) (d.secondScale⁻¹ • dt₁)

def alpha (p : Vec) : Alternating CornerTangent ℝ 1 := p 0 • dt₀ + p 1 • dt₁

theorem continuous_momentum : Continuous momentum := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst.fst
  · exact continuous_snd.fst

end Yamabe.Surgery.ToricCorner

end

end

end OAI
