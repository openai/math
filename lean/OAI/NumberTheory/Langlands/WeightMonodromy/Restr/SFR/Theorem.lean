module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Surface
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Pages
public import OAI.NumberTheory.Langlands.GField
public import OAI.NumberTheory.Langlands.FinPlace.OverPrime
public import OAI.NumberTheory.Langlands.PlacesRational
public import OAI.NumberTheory.Langlands.Place.Weight
public import OAI.NumberTheory.Langlands.PlacesFrobenius

/-!
# Simultaneous Frobenius restrictions

Target for `diagram:main` (`diagram:descent`) of Paper 7 Part 6:
`SimultaneousFrobeniusRestrictions`.

Through the definitions below, then modules Surface, Base and Pages,
reader can find all the required properties. **All categories in opposite direction** from
the statement in the paper: jet → slab → sections.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac

open Classical in
/-- The places over tracked primes. -/
def places (K : GField) (track : Finset Nat.Primes) : Finset (FinPlace K) :=
  track.biUnion (FinPlace.placesOver K)

def Unram (K : GField) (p : Nat.Primes) : Prop :=
  (FinPlace.ratEquiv.symm p).Unram K

/-- `addr`: the finite set of address primes **other than**
the prime of right padding. `Y`: labels, e.g. `K.G` itself. -/
def sites (K : GField) (track addr : Finset Nat.Primes) (Y : Type) [MulAction K.G Y]
    (v : places K track) : Site addr Y where
  n := v.val.toPlace.weight
  addr := if h : v.val.p ∈ addr then some ⟨v.val.p, h⟩ else none
  L := Real.log v.val.p.val
  frob := MulAction.toPerm (v.val.arFrob ℚ)

/-- Witness: a single plane category, surface and page flags. -/
structure Solution (K : GField) (track addr : Finset Nat.Primes)
    (Y : Type) [MulAction K.G Y] (Ω : Type) (r n : ℕ) (c : ℝ) where
  C : Ac.{0}
  D : Ac.{0}
  [abelC : Abel C]
  [measuredC : Measured C]
  [abelD : Abel D]
  [measuredD : Measured D]
  surface : Surface C (places K track) addr Y
  surface_law : surface.Law (sites K track addr Y) (NumberField.rootDiscr K) c
  flags : Flags Ω r n C D
  flags_law : flags.Law

attribute [instance] Solution.abelC Solution.measuredC Solution.abelD Solution.measuredD

/-- The assertion. Stronger ranges (e.g., no lower bound on tracked
primes). Constant c depends only on p_* (exponent absolute).
Directions reversed; s-coordinate = minus log(radius). -/
def SimultaneousFrobeniusRestrictions : Prop :=
  ∀ pstar : Nat.Primes, 29 ≤ pstar.val →
  ∃ c : ℝ, 8 ≤ c ∧
    ∀ K : GField, Unram K pstar →
    ∀ track addr : Finset Nat.Primes, (∀ p ∈ track, Unram K p) →
    ∀ (Y : Type) [Finite Y] [Nonempty Y] [MulAction K.G Y],
      (∀ a b : Y, ∃ g : K.G, g • a = b) →
    ∀ (Ω : Type) [Finite Ω] [Nonempty Ω] (r n : ℕ), 2 ≤ r →
      Nonempty (Solution K track addr Y Ω r n c)

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
