module

public import OAI.NumberTheory.Langlands.FiniteProjective
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

@[expose] public section

namespace OAI.NumberTheory.Langlands

/-- The property of being a finite projective module of constant rank `n`. -/
structure HasRank (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ) : Prop
    extends FiniteProjective R M where
  rank : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n

end OAI.NumberTheory.Langlands
