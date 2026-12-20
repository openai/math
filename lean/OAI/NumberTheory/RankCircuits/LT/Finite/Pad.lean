module

public import OAI.NumberTheory.RankCircuits.LT.Match.Local
public import OAI.NumberTheory.RankCircuits.LT.Theta.Flute.Ade
public import OAI.NumberTheory.RankCircuits.LT.Geo.Matches
public import OAI.NumberTheory.RankCircuits.LT.Finite.Guide

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology
open GL2

/-- `S` indexes good primes. `badPlaces` are the places over primes outside `S`. -/
def badPlaces (K : Type) [Field K] [NumberField K] (S : Set Nat.Primes) : Set (Place K) :=
  {v | ∃ p ∉ S, v.row = some p}

variable {K : Type} [Field K] [NumberField K]

/-- Whittaker projector. -/
structure Pad (S : Set Nat.Primes) (W : Amp (GL2 (Ade K))) : Prop where
  idem : W * W = W
  selfadj : star W = W
  rooted : W.Local (badPlaces K S)
  level : ∀ᶠ g in 𝓝 1, Rooted (badPlaces K S) g → Amp.point g * W = W
  pin {f : GL2 (Ade K) → ℂ} (hf : Continuous f)
    (he : ∀ x g, f (upper x * g) = Ade.ψ x * f g)
    {t : (Ade K)ˣ} (ht : Rooted (badPlaces K S) (diagA t)) :
    W.act f (diagA t) = 0 ∨ Amp.point (diagA t) * W = W

/-- Sequence of Whittaker projectors not losing evaluation at identity in the limit. -/
structure Pads (S : Set Nat.Primes) (W : ℕ → Amp (GL2 (Ade K))) : Prop where
  pad (n : ℕ) : Pad S (W n)
  limit {f : GL2 (Ade K) → ℂ} (hf : Continuous f)
    (he : ∀ x g, f (upper x * g) = Ade.ψ x * f g) :
    Tendsto (fun n => W n f) atTop (𝓝 (f 1))

class PadLaw : Prop where
  paired {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
      (t : Flight F E) (ht : t.Guided) (S : Set Nat.Primes) (hs : S ∈ cofinite) :
    ∃ (W : ℕ → Amp (GL2 (Ade E))) (V : ℕ → Amp (GL2 (Ade F))),
      Pads S W ∧ Pads S V ∧ (∀ n, t.Matches (W n) (V n)) ∧
      (∀ n, (W n).push (GL2.map (Ade.map t.job)) = W n)

end OAI.NumberTheory.RankCircuits.LT
