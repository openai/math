module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press.Lease
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Burst
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Capacity assertion

Sector pulses in B, mapped, amplified by X, summed. limsup cap on
these configurations for any reliable collection with pulses emitted
at a fixed point x.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press

open scoped Ac
open Filter

variable {τ : Type} {N C : Ac.{0}} [Tensor C]
variable {σ : Type} [Finite σ] (f : AF N C)
variable (X : σ → C) {B : σ → N} {Y : σ → C}
variable (e : ∀ s, IsoA (Y s) (f (B s)))

def surround {n : ℕ} (b : ∀ s, Burst τ (B s) n) :
    Burst τ (bipro fun s => X s ⊗ₒ Y s) n :=
  .sum fun s => (((b s).map f).pull (e s)).map (tLeft _)

variable [Abel C] [Measured C] [LengthComplete C]

structure CapLimit {L : Type} (a : ∀ s, Lease τ L (B s))
    (U : Sb (bipro fun s => X s ⊗ₒ Y s)) (x : L) (β : EReal) : Prop where
  lt_top : β < ⊤
  eventually : ∀ t : ℝ, β < t →
    ∀ᶠ d : ℕ in atTop, ∀ (n : ℕ) (b : ∀ s, Burst τ (B s) n),
      (∀ s i, (a s).emits x d ((b s).pulse i)) →
      (surround f X e b).Reliable →
      (surround f X e b).cap U ≤ d * rk U + t

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press
