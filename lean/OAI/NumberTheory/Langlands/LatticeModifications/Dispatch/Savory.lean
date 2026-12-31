module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dispatch.Menu
public import OAI.NumberTheory.Langlands.LatticeModifications.Bay.Slide
public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Salt

/-!
Catering requirement on the unary side of a paired detector.

Unary fees on the base province are fixed under sliding.
When more provinces are also allowed, the menu probes
can be salty rather than drawn from the base province.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Dispatch

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {q : Nat.Primes}
  {l : S.Scope q}

structure Savory (s : Spire l) (P : Province l) (allows : Province l → Prop) : Prop where
  menu : Menu s.q (Bay.Slide s.q) (Worth.Salty s P allows)
  fixed : ∀ g, P.O.Valid g → ∀ x y, Bay.Slide s.q x y →
    g (P.site _ x) = g (P.site _ y)

end OAI.NumberTheory.Langlands.LatticeModifications.Dispatch
