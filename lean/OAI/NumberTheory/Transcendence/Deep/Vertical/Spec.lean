module

public import OAI.NumberTheory.Transcendence.Deep.N.Cloud
public import OAI.NumberTheory.Transcendence.MumfordTate.B.Setup
public import OAI.NumberTheory.Transcendence.MumfordTate.B.Epsilon
public import OAI.NumberTheory.Transcendence.Curves.RCost.Supply
public import OAI.NumberTheory.Transcendence.Curves.RCost.Split
public import OAI.NumberTheory.Transcendence.MumfordTate.F.FAppend
public import OAI.NumberTheory.Transcendence.Curves.Taylor.Spectral

/-!
# Vertical section supply

Interface from the vertical estimate (§V, plus the section estimates
of §R) to the packet contradiction (§B). Roughly: many globally short
sections, integral vertically at all events.

`Vertical` is a predicate for flavors of clouds. To be verified
for a particular flavor (involving pole bounds) of use in the
packet construction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep

open Curves MumfordTate.B
open scoped Matrix

namespace Cloud

variable {p : ℕ} [Fact p.Prime] {L : Line ℚ} {l : ℕ}
  {A : Cover L} {I J : Type} [Fintype J] [DecidableEq J]
  (g : Cloud p l A I) (M : Unipotent I J)

/-- Value at an event: evaluation followed by the unipotent shift. -/
def value (x : Fin l × J → PX.H p A) (ω : g.Event) : J → g.R :=
  M.atX (g.shift ω) *ᵥ (g.ev ω ∘ Eps.packet x)

/-- Finite-place bounds. -/
structure Allowed (u : Fin l × J → A) : Prop where
  regular (i) : u i ∈ A.reg
  vertical (ω j) : ‖g.value M (PX.ι p A ∘ u) ω j‖ ≤ 1
  other (q : ℕ) [Fact q.Prime] (hne : q ≠ p) (i) :
    A.spectral (algebraMap ℚ ℂ_[q]) (u i) ≤ 1

end Cloud

open Curves.RCost MumfordTate.L MumfordTate.F Filter

/-- Supply of short sections for any unipotent packet, with a height bound
independent of the packet, the ε length, and the cloud-cost parameter. -/
def Vertical (p : ℕ) [Fact p.Prime] (B : Base) (flavor : Flavor p B.line) : Prop :=
  ∀ bad : Set ℕ, bad.Finite → ∀ growth ρ : ℝ, 0 < ρ →
    ∃ H : ℝ, 1 ≤ H ∧
    ∀ (l : ℕ) [NeZero l] (I J : Type) [Fintype J] [DecidableEq J]
      (M : Unipotent I J) (c : ℕ),
    ∀ᶠ m : ℕ in atTop,
    ∀ A : Cover B.line, A.Regular →
      (∀ q : Nat.Primes, q.val ∉ bad → GoodModel B A q.val) →
      A.deg ≤ Real.exp (growth * m) →
      ∀ g : Cloud p l A I, flavor m c l A I g → g.Fair m c →
      ∀ n : ℕ, m ≤ n → Many (Fin l × J) ρ (H * n) n (g.Allowed M)

end OAI.NumberTheory.Transcendence.Deep
