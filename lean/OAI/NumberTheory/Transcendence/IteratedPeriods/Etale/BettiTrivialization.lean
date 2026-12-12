module

public import OAI.NumberTheory.Transcendence.Lefschetz.Stiff

/-! # Trivializations of Betti cohomology along paths -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Etale

open CategoryTheory Betti SpaceOver

variable {B L : Type} [TopologicalSpace B] [TopologicalSpace L]
  {C : Type*} [Category* C]
  (A : Cell C) (D : C ⥤ SpaceOver L)
  (s : C(B, L)) (R : Type) [Ring R]

/-- A common finite model for each fiber, preserved by Betti path transport. -/
structure BettiTrivialization (h : A.Stiff D s) (i : ℤ) where
  M : AddCommGrpCat.{0}
  finite : Finite M
  eqv (b : B) : A.HS (D ⋙ fiber (s b)) R i ≃+ M
  tr {a b : B} (p : Path.Homotopic.Quotient a b) (x) :
    eqv b (h.tr R i p x) = eqv a x

attribute [instance] BettiTrivialization.finite

end OAI.NumberTheory.Transcendence.IteratedPeriods.Etale
