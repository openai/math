module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Summer
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Bank

/-!
# ERA terminal terms before density

Visibility claim limited to focus single-chip weights;
not a proof!
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open ArithmeticShtukas Mountain MGL
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  (l : S.Scope p) [HaveLocale]

def season (A : Set (AutoSpace S.n F)) (V : Set (Offset S.n F)) :
    Terms (Worth.Mask S) l.Weight :=
  { l.summer A V with light := {w | l.Display A w} }

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
