module

public import OAI.NumberTheory.Transcendence.Groups.Group.Relations
public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.Semistable
public import OAI.NumberTheory.Transcendence.MumfordTate.Padic.Defs

/-!
# Geometric inputs specific to the lifting theorem
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift

open Deep Groups Matrix Arith.Local

variable {K : IntermediateField ℚ ℂ} [NumberField K]
  {n : Type} [DecidableEq n] [Fintype n]

/-- Good integral crystalline periods at large primes. -/
def ACGood (X : Sys K n) : Prop :=
  ∃ N b : ℕ, ∀ (p : Nat.Primes), b < p.val → ∀ ι, ∃ e,
    ∀ j, BD.t e ^ N * glEntries (X.ppD p ι) j ∈ ACBD p

/-- For any fixed place above ℓ, inertia acts unipotently on all
the p-adic realizations for p ≠ ℓ after restricting to an open subgroup
independent of p. -/
def UniformUnipotent (X : Sys K n) : Prop :=
  ∀ (ℓ : Nat.Primes) (ι : qbar →+* Qpbar ℓ),
    ∃ H : Subgroup (GQp ℓ), IsOpen (H : Set (GQp ℓ)) ∧
      ∀ (p : Nat.Primes), p ≠ ℓ → ∀ (g : localGal K ι),
        g.val ∈ H → g.val ∈ inertia ℓ →
        IsNilpotent ((X.rhoAdic p (resK K ι g)).val - 1)

def GeometricInput (geo : GeoPred) : Prop :=
  ∀ {K : IntermediateField ℚ ℂ} [NumberField K]
    {n : Type} [DecidableEq n] [Fintype n] (X : Sys K n),
    geo K X → ACGood X ∧ UniformUnipotent X

end OAI.NumberTheory.Transcendence.MumfordTate.JLift
