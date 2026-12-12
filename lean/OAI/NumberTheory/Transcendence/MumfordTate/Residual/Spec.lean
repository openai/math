module

public import OAI.NumberTheory.Transcendence.MumfordTate.E.BaseDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Basic
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Defs

/-!
# Statement: residual orbit cardinalities

Paper 1 corollary `cor:C-residual`.

In integral frames, i.e. Betti coordinates respect the chosen fixed
lattice, the same at all primes; `ρ` packages the integral matrices.
This means considering **all** geometric systems in such frames (as for
the theorem on integral spans, cf. `E.GeometricTheorem`; in particular
no loss of generality by using the lattice basis itself). We use the
system group, identified with the rational arithmetic group by the
main comparison theorem.

We phrase for any MHS realizing the system; the comparison theorem
for actual systems ensures it, with the geometric MHS.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.Residual

open Groups Matrix Filter

variable {n : Type}

/-- Extend the given rational subspace. -/
def extension (V : Submodule ℚ (n → ℚ)) : Submodule ℂ (n → ℂ) :=
  Submodule.span ℂ ((fun v => Rat.cast ∘ v) '' (V : Set (n → ℚ)))

/-- Reduction using the saturated intersection with the lattice. -/
def reduce (V : Submodule ℚ (n → ℚ)) (p : Nat.Primes) :
    Submodule (ZMod p.val) (n → ZMod p.val) :=
  Submodule.span _ ((fun v => Int.cast ∘ v) '' { v : n → ℤ | Int.cast ∘ v ∈ V })

/-- Orbit law: if Hodge condition, orbit finite and eventually
the same size in reduction; otherwise residual sizes tend to infinity. -/
structure Law {α : Type} (hodge : Prop) (orbit : Set α) (sizes : Nat.Primes → ℕ) :
    Prop where
  finite : hodge → orbit.Finite
  exact : hodge → ∀ᶠ p in cofinite, sizes p = orbit.ncard
  growth : ¬ hodge → Tendsto sizes cofinite atTop

variable [DecidableEq n] [Fintype n] {K : IntermediateField ℚ ℂ}

/-- Assertions for one geometric system. Reduction of vectors via
`Rat.cast`, thus intended for primes away from a fixed denominator
(the other primes do not affect the conclusion). -/
structure Dichotomy (X : Sys K n) (M : MHS n) (ρ : GK K →* GL n ZHat) : Prop where
  subspace (V : Submodule ℚ (n → ℚ)) :
    Law (M.IsSub (extension V))
      (Set.range fun g : X.group => (extension V).map g.val.val.mulVecLin)
      (fun p => (Set.range fun σ => (reduce V p).map
        (E.residualRep ρ p (ZMod p.val) σ).val.mulVecLin).ncard)
  vector (v : n → ℚ) :
    Law (M.IsHodge (Rat.cast ∘ v))
      (Set.range fun g : X.group => g.val.val *ᵥ (Rat.cast ∘ v))
      (fun p => (Set.range fun σ =>
        (E.residualRep ρ p (ZMod p.val) σ).val *ᵥ (Rat.cast ∘ v)).ncard)

/-- Result, in all integral frames. -/
def Result (geo : GeoPred) : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K]
    (n : Type) [DecidableEq n] [Fintype n]
    (X : Sys K n), geo K X →
    ∀ (M : MHS n), X.HasMHS RI.hod M →
    ∀ (ρ : GK K →* GL n ZHat),
      (∀ p g, X.rho p g = realize ρ p g) →
      Dichotomy X M ρ

end OAI.NumberTheory.Transcendence.MumfordTate.Residual
