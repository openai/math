module

public import OAI.NumberTheory.Langlands.MotionContact
public import OAI.NumberTheory.Langlands.TimeGroup.Unlambda
public import OAI.NumberTheory.Langlands.ExplicitArchDefs

/-!
# Regularization of place contact

We use normalized tests (`f = √R b` for P3 graph `b`). Archimedean subtraction is
inside the integral, avoiding a cutoff limit (equivalence for smooth tests separately).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory TimeGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def regCut : Place ℚ → ℝ → ℝ
  | .finite _, t => if t = 0 then 1 else 0
  | .infinite _, t => Real.exp (-|t| / 2)

def regCoeff : Place ℚ → ℝ
  | .finite _ => 0
  | .infinite _ => -2 * (digammaℝ 1).re

def regSub {G : Type*} [One G] (p : Place ℚ) (f : TimeGroup G → E)
    (z : TimeGroup G) : E := f z - regCut p z.1.toAdd • f 1

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

def PlacePt.symContact (x : PlacePt K) : Measure (TimeGroup K) := unlambda x.contact

/-- Regularized contact value (P3 `bar λ_x(b)` for `f = √R b`). -/
def PlacePt.reg (x : PlacePt K) (f : TimeGroup K → E) : E :=
  regCoeff x.rational • f 1 + ∫ z, regSub x.rational f z ∂x.symContact

end OAI.NumberTheory.Langlands
