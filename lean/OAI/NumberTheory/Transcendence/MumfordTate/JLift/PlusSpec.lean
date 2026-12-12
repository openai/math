module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.StrongTI

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift.Plus

open J Deep Groups Matrix Arith.Local

variable {K : IntermediateField ℚ ℂ} [NumberField K]
  {n : Type} [DecidableEq n] [Fintype n]

/-- Extended lifting conclusion with two thresholds. -/
def Enhanced (X : Sys K n) (r : Report n) (b : ℕ) : Prop :=
  ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (h : X.componentField ≤ L),
    NumberField.IsTotallyComplex L ∧
    ∃ s : GK L →* GL (Fin r.cover.m) AF, Continuous s ∧
      (∀ g, s g ∈ r.cover.H.pts AF) ∧
      (∀ p g, r.cover.q (coords s p g) =
        (X.base (X.le_componentField.trans h)).rhoAdic p g) ∧
      LocalProperties r.cover.H (coords s) ∧
      FullProduct r.cover.H (coords s) ∧
      -- Full integral image for all primes beyond the thm:J report bound.
      (∀ p : Nat.Primes, r.b < p.val →
        Set.range (coords s p) = rationalize p '' r.cover.H.pts ℤ_[p]) ∧
      -- Explicit thresholds in LocalProperties.
      (∀ p : Nat.Primes, b < p.val → ∀ ι : qbar →+* Qpbar p,
        PeriodProperty r.cover.H (BC p) (fun g => coords s p (resK L ι g))) ∧
      (∀ p ℓ : Nat.Primes, p ≠ ℓ → b < ℓ.val → ∀ ι : qbar →+* Qpbar ℓ,
        ∀ g ∈ J.inertiaAt L ι, coords s p g = 1)

/-- Effective bound separates from the image report; it comes
from geometry applied *downstairs* over the original base. -/
structure Widespread (X : Sys K n) (b : ℕ) : Prop where
  crystalline (p : Nat.Primes) (hp : b < p.val) (ι : qbar →+* Qpbar p) :
    BTrivial (BC p) (fun g => X.rhoAdic p (resK K ι g))
  unramified (p ℓ : Nat.Primes) (ne : p ≠ ℓ) (hl : b < ℓ.val)
    (ι : qbar →+* Qpbar ℓ) (g : GK K) (hg : g ∈ J.inertiaAt K ι) :
    X.rhoAdic p g = 1

def Upgrade : Prop :=
  ∀ geo, EveryTI geo →
    ∀ {K : IntermediateField ℚ ℂ} [NumberField K]
    {n : Type} [DecidableEq n] [Fintype n] (X : Sys K n),
    geo K X →
    ∀ b, Widespread X b →
      ∀ r : Report n, CorrectFor X r →
        Enhanced X r b

end OAI.NumberTheory.Transcendence.MumfordTate.JLift.Plus
