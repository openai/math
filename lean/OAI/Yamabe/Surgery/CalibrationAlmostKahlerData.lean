module

public import OAI.Yamabe.Surgery.CalibrationData
public import OAI.Yamabe.Monopole.AlmostKahlerDef

namespace OAI

/-!
# Pointwise bridge to twisted almost Kähler data

The signed recipe stores the metric, weight, log derivative, area, and
a bouquet of pairs (β,n). We extract tripod data of **both signs**,
with bare n₀ = n − d log(q) ∧ β as well as weighted n.

`τ` and `Bound` are the twisted almost Kähler torsion sizes and pointwise bounds of interest.
-/

set_option autoImplicit false
@[expose] public noncomputable section
namespace Yamabe.Surgery
open Manifolds Monopole

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Components of twisted almost Kähler tripod data from one sign. -/
def SignedCalibration.trio (w : SignedCalibration E) : Set
    (Alternating E ℝ 2 × Alternating E ℂ 2 × Alternating E ℂ 3 × Alternating E ℂ 3) :=
  (fun p => (w.area, p.1, p.2 - w.logDerivative ⋏ᵣ p.1, p.2)) '' w.phaseClass

def CalibrationClass.almostKahler (w : CalibrationClass E) : TwistedAlmostKahler E :=
  ⟨w.weight, ⋃ u : SignedCalibration E, ⋃ (_ : u.forgetSign = w), u.trio⟩

def SignedCalibration.almostKahler (w : SignedCalibration E) : TwistedAlmostKahler E :=
    w.forgetSign.almostKahler

def SignedCalibration.torsion (w : SignedCalibration E) : TwistedAlmostKahler.Torsion :=
    TwistedAlmostKahler.torsion w.metric w.almostKahler

/-- `TwistedAlmostKahler.Bound` specialized to recipes. -/
structure SignedCalibration.Bound (B C : ℝ) (w : SignedCalibration E) : Prop where
  weight : w.weight ∈ Set.Icc B⁻¹ B
  bare : w.torsion.bare ≤ C
  norm : w.torsion.norm ≤ B
  torsionRatio : w.torsion.p ≤ 0.8

def CalibrationClass.torsion (w : CalibrationClass E) : TwistedAlmostKahler.Torsion :=
    TwistedAlmostKahler.torsion w.metric w.almostKahler

/-- `TwistedAlmostKahler.Bound` specialized to recipes. -/
structure CalibrationClass.Bound (B C : ℝ) (w : CalibrationClass E) : Prop where
  weight : w.weight ∈ Set.Icc B⁻¹ B
  bare : w.torsion.bare ≤ C
  norm : w.torsion.norm ≤ B
  torsionRatio : w.torsion.p ≤ 0.8

/-- Pack two complex numbers as E4 coordinates. -/
def packQuad : ℂ × ℂ →L[ℝ] E4 :=
  let y := ContinuousLinearMap.fst ℝ ℂ ℂ
  let z := ContinuousLinearMap.snd ℝ ℂ ℂ
  E4.equiv.symm.toContinuousLinearMap ∘L ContinuousLinearMap.pi
    ![Complex.reCLM ∘L y, Complex.imCLM ∘L y, Complex.reCLM ∘L z, Complex.imCLM ∘L z]

/-- The E4 coframe of the pair of complex forms. -/
def mkQuad (e f : Alternating E ℂ 1) : E →L[ℝ] E4 :=
  packQuad ∘L e.to1.prod f.to1

end Yamabe.Surgery

end

end OAI
