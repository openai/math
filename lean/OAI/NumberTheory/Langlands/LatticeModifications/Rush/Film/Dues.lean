module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Bill
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Direct

/-!
# The dues to terminal fees
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film

open Supply Emission

variable {E : Type} [Field E] [NumberField E]
  {g : FieldSetup E} {p : Nat.Primes} {l : g.Scope p} {y : ℕ → g.QuakeShape}
  {I J : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {S : Script}

variable (q : Film l K S)

variable [Serre.Available.{0}] (D : Depot K)
variable {R : Theme I} {x : Years K R} {V : UFrame J} {b : U.Branch (stage V)}

/-- Unnormalized. -/
def dues (c F : Face) (T : J → Terrain l y) (W : J → ℝ)
    (k : Shift x b (q.finalYears W)) (i : R.Pad U)
    (f : ∀ j, (q.terminal D c F (T j) (W j)).C.Obj → ℂ) :
    (D.hub x c i).C.Obj → ℂ :=
  Lab.Venue.bill V _ (q.direct D c F T W k i) f

end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
