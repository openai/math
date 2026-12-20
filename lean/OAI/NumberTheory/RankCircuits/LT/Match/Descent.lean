module
public import OAI.NumberTheory.RankCircuits.LT.Match.Adams
public import OAI.NumberTheory.RankCircuits.LT.Whit.Occurs
public import OAI.NumberTheory.RankCircuits.LT.Arch.Auxiliary
public import OAI.NumberTheory.RankCircuits.LT.Finite.Guide
public import OAI.NumberTheory.RankCircuits.LT.Base.Transfer

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open Filter

namespace Flight

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

/-- A system descending `a`. -/
structure Down (t : Flight F E) (S : Set Nat.Primes) (a : Tones E)
    (ω : (Ade F)ˣ →* ℂ) (b : Tones F) : Prop where
  occurs : Occurs S ω b
  norm : ∀ x, ω (t.NAU x) = 1
  tone : ∀ p ∈ S, ∀ w : Spot E (some p),
    a p w = adams (t.stretch (w.under t.i)) (b p (w.under t.i)) (ω (w.under t.i).P)

/-- Inputs to cyclic descent. -/
structure Summit (t : Flight F E) (S : Set Nat.Primes) (a : Tones E) : Prop where
  guided : t.Guided
  ac : AllComplex E
  cofin : S ∈ cofinite
  good : ∀ p ∈ S, Good E p
  escape : ∃ p ∈ S, ∃ v : Spot F (some p), ¬ t.Split v
  occurs : Occurs S 1 a
  stable : ∀ p ∈ S, ∀ w : Spot E (some p), a p (w.under t.job) = a p w
  aux : t.Aux S (fun p w => a p w = -2)

end Flight

class Descent : Prop where
  descend {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
      {t : Flight F E} {S} {a} (h : t.Summit S a) :
    ∃ ω b, t.Down S a ω b
  cubic {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
      {t : Flight F E} {S} {a} (h : t.Summit S a) (hd : t.d = 3) :
    ∃ b, t.Down S a 1 b ∧
      ∀ b', t.Down S a 1 b' → ∀ p ∈ S, ∀ v, b' p v = b p v

end OAI.NumberTheory.RankCircuits.LT
