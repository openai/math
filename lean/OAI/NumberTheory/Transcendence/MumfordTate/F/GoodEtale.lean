module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Basic
public import OAI.NumberTheory.Transcendence.Arith.Local.Action

/-!
# Uniform unramifiedness of étale realizations
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open MumfordTate Arith.Local Filter

variable {K : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]
variable (X : Sys K n)

/-- Local inertia acts trivially on all prime-to-`p` realizations,
at every place above `p`. -/
def GoodEtaleAt (p : Nat.Primes) : Prop :=
  ∀ ℓ : Nat.Primes, ℓ ≠ p →
    ∀ ι : qbar →+* Qpbar p, ∀ g ∈ inertia p,
      ∀ σ : GK K, (∀ x, ι (σ.val x) = g (ι x)) →
        X.rho ℓ σ = 1

/-- Prime-to-`p` realizations unramified for all but finitely many `p`. -/
def GoodEtale : Prop :=
  ∀ᶠ p in cofinite, X.GoodEtaleAt p

end OAI.NumberTheory.Transcendence.Groups.RSys
