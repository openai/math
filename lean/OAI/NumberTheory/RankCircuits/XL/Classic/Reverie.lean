module
public import OAI.NumberTheory.RankCircuits.XL.Classic.Signal
public import OAI.NumberTheory.RankCircuits.XL.Classic.Stages

/-! Signal to weak modularity signature. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto

class Reverie : Prop where
  weak {A : Atlas} {p : Primes} {t : Primes → ℤ_[p]} :
    2 < p.val → Signal p t → (∀ᶠ q in cofinite, t q = A.trace q) → A.WeakMod

end OAI.NumberTheory.RankCircuits.XL.Classic
