module

public import OAI.NumberTheory.Langlands.PNT.Ideals
public import OAI.NumberTheory.Langlands.EulerData.LFuncDefs
public import OAI.NumberTheory.Langlands.MerUnits.Order

/-!
Sharp and standard PNT for L-functions (interface).
There is no rank, conductor, or field restriction in the uniform bound.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.PNT
open Real

section
variable {F : Type} [Field F] [NumberField F] (D : EulerData F)

/-- Prime coefficient. -/
def primeCoeff (v : FinPlace F) : ℂ := (D.roots v).sum

/-- Basic hypotheses. The completion may have poles only at 0 and 1,
and has a pole of order exactly b at 1 (b=0 means finite nonzero there). -/
structure Admissible (b : ℕ) : Prop where
  tempered : D.Tempered
  continuation : D.HasContinuation
  fe : ∃ ε, D.HasFE ε
  order : D.completed.QuotOrderOne
  poles : ∀ z, D.completed.ord z < 0 → z = 0 ∨ z = 1
  at_one : D.completed.ord 1 = -(b : ℤ)

/-- All zeros of the completion on the critical line (Re = 1/2). -/
def OnLine : Prop := ∀ z, 0 < D.completed.ord z → z.re = 1/2

/-- A zero free region. -/
def HasRegion : Prop :=
  ∃ c > 0, ∀ z, 0 < D.completed.ord z → z.re ≤ 1 - c / log (2 + |z.im|)

/-- Archimedean cost. -/
def logCost : ℝ :=
  max (log D.conductor) 0 + (D.shifts.map (fun μ => log (2 + ‖μ‖))).sum

/-- Total size parameter from pole order, degree, shifts and max number of roots. -/
def sizeCost (b R : ℕ) : ℝ :=
  1 + b + Module.finrank ℚ F * R + D.shifts.card
end

class EulerPNT : Prop where
  standard {F : Type} [Field F] [NumberField F] {D : EulerData F} {b : ℕ}
    (hD : Admissible D b) (hz : HasRegion D) :
    HasPNT (ideals F) (primeCoeff D) (b : ℂ)
  sharp {F : Type} [Field F] [NumberField F] {D : EulerData F} {b : ℕ}
    (hD : Admissible D b) (hz : OnLine D) :
    HasSharpPNT (ideals F) (primeCoeff D) (b : ℂ)
  uniform : ∃ C : ℝ, 0 < C ∧
    ∀ {F : Type} [Field F] [NumberField F] {D : EulerData F} {b R : ℕ},
    Admissible D b → OnLine D → (∀ v, (D.roots v).card ≤ R) →
    ∀ X : ℝ, 1 ≤ X →
    ‖(ideals F).theta (primeCoeff D) X - X • (b : ℂ)‖ ≤
      C * √X * (1 + log X) * (logCost D + sizeCost D b R * (1 + log X))

end OAI.NumberTheory.Langlands.PNT
