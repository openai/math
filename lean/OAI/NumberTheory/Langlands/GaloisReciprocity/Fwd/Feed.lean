module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Packet.Registry
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Clear

/-!
# Packet supply
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

open FRep Filter

variable {ℓ : ℕ} [Fact ℓ.Prime]

structure Feeds (ι : QpBar ℓ ≃+* ℂ) (a : ℤ) (X : FRep (QpBar ℓ) (AbsGal ℚ))
    (omitSet : Set (FinPlace ℚ)) (s : Signal) : Prop where
  good (v : FinPlace ℚ) : v.p ∈ s.good ↔ v ∉ omitSet ∧ X.Good v
  powers (v : FinPlace ℚ) : v.p ∈ s.good → ∀ j : ℤ, X.dim * s.rho v.p j = note ι a X v j

def Supply [PeriodRings] : Prop :=
  ∀ {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ} {a : ℤ} {X : FRep (QpBar ℓ) (AbsGal ℚ)},
    Clear ι a X → X.Simple → ∀ D : Set (FinPlace ℚ), D.Finite →
      ∃ P : Packet, P.Valid ∧ Nonempty P.Registry ∧ Feeds ι a X D P.sig

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
