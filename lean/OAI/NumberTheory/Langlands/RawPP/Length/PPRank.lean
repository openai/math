module

public import OAI.NumberTheory.Langlands.PPLength

/-!
# Rank function on arrows induced by a length on a predicate system

For its relation to lengths on presented predicates see `FreeLength`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.RawPP.Length

variable {C : Ac} {S : RawPP C} {G : Type} [AddCommGroup G]

/-- The length of the range. -/
def rank (L : S.Length G) {X Y : C} (f : Mor X Y) : G :=
  L (S.map f ⊤)

end OAI.NumberTheory.Langlands.RawPP.Length
