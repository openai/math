module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.Common
public import OAI.NumberTheory.Transcendence.MumfordTate.E.EffectiveDefs

/-!
# Interfaces for the residual argument

* `ResidualPlus` supplements `Residual` with capturing p-primary elements,
useful in the principal-layer argument.
* `RBAlgorithm` passes from effective degree-`d` relation data to effective
low-degree density in the model.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Matrix Effective

variable {n : Type} [DecidableEq n] [Fintype n] {G : Model n} {K : IntermediateField ℚ ℂ}

structure ResidualPlus (c : Cover G) (ρ : GK K →* GL n ZHat) (p : Nat.Primes) : Prop
    extends Residual c ρ p where
  primary (x) (m : ℕ) : x ∈ (redRep ρ p).range → x^(p.val^m) = 1 → x ∈ S ρ p

class RBAlgorithm : Prop where
  rb : Can (
    ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n],
    finData n ⟶ₑ INPUT G : Model n,
    ALL (K : IntermediateField ℚ ℂ) (ρ : GK K →* GL n ZHat)
      (_ : G.pts ℂ = (E.piGroup ρ : Set (GL n ℂ))),
    E.ComputeEquations ρ ⟶ₑ rbTask G ρ)

end OAI.NumberTheory.Transcendence.MumfordTate.J
