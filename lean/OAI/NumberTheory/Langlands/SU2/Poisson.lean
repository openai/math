module

public import OAI.NumberTheory.Langlands.SU2Basic
public import OAI.MeasureTheory.Langlands.HaarProb
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Compact factor density (definitions)
P2.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.SU2

open MeasureTheory.Langlands
open _root_.MeasureTheory

/-- Reciprocal of det(1−ru). At r = 1 choose value zero at the singularity. -/
def poisson (r : ℝ) (u : SU2) : ℝ := (1 - 2 * r * u.re + r ^ 2)⁻¹

def poissonMeasure (r : ℝ) : Measure SU2 :=
  (haarProb SU2).withDensity (fun u => ENNReal.ofReal (poisson r u))

variable {G : Type*}

open Classical in
/-- Density pushed to a quotient, explicitly. At r = 1 the value at a point
of singularity does not matter. -/
def poissonPush (σ : SU2 → G) (r : ℝ) (g : G) : ℝ :=
  if Subsingleton G then 1 else
    let u := Function.invFun σ g
    if Function.Injective σ then poisson r u
    else (poisson r u + poisson r (-u)) / 2

end OAI.NumberTheory.Langlands.SU2
