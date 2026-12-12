module

public import OAI.NumberTheory.Transcendence.MixedTate.MT.Lens

/-!
# Identification also over smaller fields

We use systems with de Rham data taken after extending to the algebraic numbers,
even when the field of the motives is smaller. The identification means this model
has the actual category.

Combined with the elementary compatibility in `MixedTate.MT.Base`, this also gives
the compatibility of these tensor categories with extension of scalars
(`lem:tate-change`): the functor at the level of concrete models is inclusion,
so each finitely generated subsystem category is unchanged. The compatibility
is given as actual monoidal isomorphism on effective mixed Tate motives;
stably use the same model prescription (formal Tate inversion).
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MixedTate.MT

open DAgm Groups

def GeneralIdentification : Prop :=
  ∃ (_ : BettiDescent) (_ : MumfordTate.ArchTheory) (_ : Cell.KunB),
    ∀ {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k] (s : k →+* ℂ),
      Identification hTate (render s)

end OAI.NumberTheory.Transcendence.MixedTate.MT
