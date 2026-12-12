module

public import OAI.NumberTheory.Transcendence.Modularity.GalEC.Trace
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform

/-!
# Weak elliptic modularity

The auxiliary `a q` are trace coefficients from the *given* equation,
merely placeholders at possibly bad primes. See `GalEC.Trace`.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.EC

open Filter

def WeakModular (E : EC ℚ) : Prop :=
  ∃ f : MixedTate.Modular.Newform, ∀ᶠ q : Nat.Primes in cofinite,
    f.a q = (E.a q : ℂ) ∧ f.eps (q : ℕ) = 1

def WeakTheorem : Prop :=
  ∀ E : EC ℚ, E.WeakModular

end OAI.NumberTheory.Transcendence.Modularity.EC
