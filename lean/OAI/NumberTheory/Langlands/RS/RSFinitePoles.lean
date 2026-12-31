module

public import OAI.NumberTheory.Langlands.StrongAPI
public import OAI.NumberTheory.Langlands.UCusp.Satake
public import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsDefs

/-!
# Finite-part pole bounds from Rankin integration

* `FiniteUpper`: upper bound (including detection of the diagonal),
  before tempering.
* `FiniteLower`: pole existence on diagonal, for tempered cusps.

Stated on positive reals; enough using imaginary twists for the
application to completed functions.
-/

public section

namespace OAI.NumberTheory.Langlands.RS

open Extensions

open Classical

variable (F : Type) [Field F] [NumberField F]

variable {F} in
/-- Finite-part upper bound laws for a single pair. Does not use
the completion data (e.g. archimedean factors) of an untempered pair. -/
structure FiniteLaw {n m : ℕ} (π : UCusp F n) (τ : UCusp F m) : Prop where
  continuation : (π.pair τ).HasContinuation
  bound (t : ℝ) (ht : 0 < t) :
    (if t = 1 ∧ ∃ h : m = n, π = h ▸ τ.dual then -1 else 0) ≤ (π.pair τ).L.ord t
  roots (v : FinPlace F)
      (hp : (π.loc (.finite v)).Spherical)
      (ht : (τ.loc (.finite v)).Spherical) :
    (π.pair τ).roots v = (π.satake v).tensor (τ.satake v)

class FiniteUpper : Prop where
  law {n m : ℕ} [NeZero n] [NeZero m] (π : UCusp F n) (τ : UCusp F m) :
    FiniteLaw π τ

class FiniteLower : Prop where
  pole {n : ℕ} [NeZero n] (π : UCusp F n) (ht : π.loc.Tempered) :
    (π.pair π.dual).L.ord 1 < 0

end OAI.NumberTheory.Langlands.RS
