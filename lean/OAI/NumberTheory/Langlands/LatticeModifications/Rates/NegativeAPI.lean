module

public import OAI.NumberTheory.Langlands.LatticeModifications.RatesSnow
public import OAI.NumberTheory.Langlands.LatticeModifications.Keen

/-! Bundle of negative-separation laws for pricing. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

structure Guard {F : Type} [Field F] [NumberField F] (S : FieldSetup F) (t : Tuner) :
    Prop where
  contact : BandContact S t
  armed {p : Nat.Primes} (l : S.Scope p) : ArmedLaw l
  snow {p : Nat.Primes} (l : S.Scope p) : SnowLaw l t
  frost {p : Nat.Primes} (l : S.Scope p) : FrostLaw l t
  cinder {p : Nat.Primes} (l : S.Scope p) : CinderLaw l t

class NegativeAPI : Prop where
  warp : WarpAPI
  sharp : WarpSharpAPI
  getGuard {F : Type} [Field F] [NumberField F] (S : FieldSetup F) (t : Tuner) : Guard S t

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
