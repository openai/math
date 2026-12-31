module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Task.Priced
public import OAI.NumberTheory.Langlands.Avg
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Terms
public import OAI.NumberTheory.Langlands.Price.PeakAPI

/-!
# ERA terminal terms

Syntax, not asserting attainment.
The grid, degree budgets fixed from S, independent of the prime,
the focus and the neighbourhood of eligible masks.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open ArithmeticShtukas Mountain MGL
variable {F : Type} [Field F] [NumberField F]

def summerGrid (S : FieldSetup F) : Detect.Signal.Grid :=
  standardGrid S.clock.totalDim ⌈(Price.peak.γ (2*S.clock.totalDim))⁻¹⌉₊

namespace Scope

variable {S : FieldSetup F} {p : Nat.Primes} (l : S.Scope p)

/-- Terms for wallet polynomiality and visibility (summer version).

* Focus A specifies support for visibility.
* V specifies eligible masks for polynomiality and visibility.
* All Bank weights are eligible for polynomiality;
  Y polynomiality statement applies when a shifted-average is furnished.

These are **terms** (criteria), not claiming all A and V can work. -/
def summer (A : Set (AutoSpace S.n F)) (V : Set (Offset S.n F)) :
    Terms (Worth.Mask S) l.Weight where
  grid := S.summerGrid
  deg := 2*S.clock.totalDim
  domain := {τ | τ.Sold S V}
  ok := {w | l.Bank w}
  avg := l.Avg
  light := {w | l.Confined w A}

end Scope

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
