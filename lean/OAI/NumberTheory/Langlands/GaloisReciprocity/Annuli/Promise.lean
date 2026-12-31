module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Frame
public import OAI.NumberTheory.Langlands.LocalFieldBasic

/-!
# Lightweight interface separating Hodge and pressure parameters

In final proofs `Pricer` will be instantiated with the actual guarantee predicate in
terms of `Market.Quote`.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli

/-- Opaque predicate for a frame having the Hodge-price guarantee at cutoff c. -/
class Pricer where
  Promise {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] {d : ι → ℕ}
    {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
    (f : Frame p d L) (k : ℕ) (sharp : Bool) (c : ℕ) : Prop

namespace Frame

export Pricer (Promise)

end Frame

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli
