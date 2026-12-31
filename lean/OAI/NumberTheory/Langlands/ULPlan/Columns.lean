module

public import OAI.NumberTheory.Langlands.ULPlan.Console
public import OAI.NumberTheory.Langlands.AF.Columns

/-!
# Array consoles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ULPlan

open scoped Ac

open Filter

universe u v

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}} [∀ i, Abel (C i)]
variable (P : ULPlan U C) [Serre.Available.{max u v}]

variable {J : Type*} [Finite J]

/-- Assemble consoles into an array console. -/
def Console.array {P : ULPlan U C} {X : J → P.cat} {x : ∀ _ : J, ∀ i, C i}
    (a : ∀ j, P.Console (X j) (x j)) :
    P.Console (bipro X) (fun i => bipro fun j => x j i) where
  A := bipro (fun j => (a j).A)
  peak := P.q.biproFrame (fun j => (a j).peak)
  side i := (P.eval i).biproFrame (fun j => (a j).side i)

abbrev arrayConsole (X : J → P.cat) :
    P.Console (bipro X) (fun i => bipro fun j => (X j).rep i) :=
  Console.array (fun j => P.unitConsole (X j))

abbrev rowConsole (J : Type*) [Finite J] (X : P.cat) :
    P.Console (copies J X) (fun i => copies J (X.rep i)) :=
  P.arrayConsole (fun _ : J => X)

abbrev rows (X : J → P.cat) (p : ∀ i, Sb (bipro fun j => (X j).rep i)) :
    Sb (bipro X) :=
  (P.arrayConsole X).take p

abbrev columns (X : P.cat) (p : ∀ i, Sb (copies J (X.rep i))) :
    Sb (copies J X) :=
  (P.rowConsole J X).take p

end OAI.NumberTheory.Langlands.ULPlan
