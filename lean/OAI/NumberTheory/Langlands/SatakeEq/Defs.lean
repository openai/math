module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsDefs

/-!
# Simultaneous Satake equations (Papers 5 and 6)

These definitions take as parameters the group `Z`, an index for finite places and a
multiset of complex roots for each place. `PlacementData` includes only data used
in the statement of the equations (no hypotheses).

In the full system we use the cofinite filter on finite places; this expresses exactly the
condition in P5 introduction and P6 Definition ex:solution: at each sufficiently high
level, after omitting a finite set of rational primes. Indeed each rational prime has
finitely many places above it, and we may throw out any additional finite set, so in
particular we can exclude all bad primes at that level (finitely many) and all rational
primes under the finitely many exceptional places (e.g., those where Satake roots aren't
specified). Thus values assigned to the root multisets at exceptional places don't matter.
More general filters allow e.g. restricting to places of absolute degree one.

We encode a placement via an actual stabilizer Frobenius `f₀` mapping to it (i.e., a
representative); its lifts in the equation are all elements with the same image as `f₀`
at that level. The placement kernels are subgroups of `Z`; the level projection
lands in a compact Lie group times the time line. In particular these kernels consist
of elements of time zero. For fixed powers and function `m`, if a lift works, it works
simultaneously for all representatives of the same placement.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.SatakeEq

open Extensions

open Filter

structure PlacementData (Z V : Type*) [Group Z] where
  levels : Filter (Subgroup Z)
  places : Filter V
  frobs : V → Set Z

variable {Z V : Type*} [Group Z]

/-- At each placement some lift satisfies `p`, with omissions allowed as in
the equations. This is useful to express common lifts across a family of solutions:
use `HasLifts d p`, then require the equations at every lift satisfying `p`. -/
def HasLifts (d : PlacementData Z V) (p : V → Z → Prop) : Prop :=
  ∀ᶠ H in d.levels, ∀ᶠ v in d.places,
    ∀ f₀ ∈ d.frobs v, ∃ f, f₀⁻¹ * f ∈ H ∧ p v f

/-- Required powers for the simultaneous equations in rank `n`. -/
def firstPowers (n : ℕ) : Set ℤ := Set.Icc 1 n

/-- Given a lift and Satake roots at one place, the identities at each power. -/
def SolvesAt (powers : Set ℤ) (roots : Multiset ℂ)
    {n : ℕ} (m : (Fin n → Z) → ℂ) (f : Z) : Prop :=
  ∀ a ∈ powers, ∀ g, ∑ i : Fin n, m (g * Pi.mulSingle i (f ^ a)) =
    roots.zpowerSum a * m g

/-- Continuous solution of the simultaneous Satake equations (with specified powers). -/
def IsSolution [TopologicalSpace Z] (d : PlacementData Z V) (powers : Set ℤ)
    (roots : V → Multiset ℂ) {n : ℕ} (m : (Fin n → Z) → ℂ) : Prop :=
  Continuous m ∧ HasLifts d fun v ↦ SolvesAt powers (roots v) m

end OAI.NumberTheory.Langlands.SatakeEq
