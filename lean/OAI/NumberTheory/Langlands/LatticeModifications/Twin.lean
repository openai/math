module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Pair
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Badge
public import OAI.NumberTheory.Langlands.LatticeModifications.Rise

/-!
Twin badge: same orchard centre in both arms.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space Wall


namespace Rise
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p}

abbrev twin (g : Rise l Unit) : Rise l (Bool × Unit) :=
  ⟨fun i => g.y i.2, fun i => g.neutral i.2⟩

example (g : Rise l Unit) : g.twin.shape g.twin.base = (g.shape g.base).duo := rfl
end Rise

namespace Wall.Badge
open Shape
variable {R : Roster} {S : Shape R} {A : R.Alg}

def twin (b : Badge S A) : Badge S.duo A where
  data i := b.data i.2
  g i := b.g i.2
  mark i := b.mark i.2

theorem twin_low (b : Badge S A) (l) (i) :
    b.twin.low l i = b.low l i.2 := rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Badge
