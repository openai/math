module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.FamilyCalibration
public import Mathlib.Algebra.Module.Lattice
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.EssentialFiniteness

/-!
# Regular singularities in a frame via test curves

For each discrete valuation ring on a test curve we ask for derivations
with respect to uniformizers and a lattice stable under every logarithmic
derivation. The family condition applies to every global frame.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.RegularSingularConnection

open Matrix IsLocalRing

section

variable {n : Type} (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {K : Type} [Field K] [Algebra ℂ K] [Algebra O K]

/-- Existence of a derivation d/dt of a test curve germ.
Included as a check. -/
def HasUniformizerDerivations (K' : Type) [Field K'] [Algebra ℂ K'] [Algebra O K'] : Prop :=
  ∀ t, Irreducible t → ∃ D : Derivation ℂ K' K',
    D (algebraMap O K' t) = 1 ∧
    Set.MapsTo D (Set.range (algebraMap O K')) (Set.range (algebraMap O K'))

/-- Test on the fraction field: one lattice stable for every t D,
D preserving O and t any parameter; indeed for any derivation
mapping the maximal ideal into itself. -/
def HasStableLattice (connection : Derivation ℂ K K → (n → K) → n → K) : Prop :=
  ∃ L : Submodule O (n → K), L.IsLattice K ∧
    ∀ (D : Derivation ℂ K K),
      (∀ a ∈ maximalIdeal O,
        D (algebraMap O K a) ∈ (algebraMap O K) '' (maximalIdeal O : Set O)) →
      Set.MapsTo (connection D) L L

end

/-- Algebraic connection in a global frame, written d+A with
A = ∑ᵢ Aᵢ d tᵢ; regular singularity in lattice curve-test convention.
The ring map to K gives the test, including pullbacks. -/
def HasRegularSingularities {R n ι : Type} [CommRing R] [Fintype n] [Fintype ι]
    (t : ι → R) (A : ι → Matrix n n R) : Prop :=
  ∀ (O K : Type)
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℂ O] [Algebra.EssFiniteType ℂ O]
    [Field K] [Algebra ℂ K] [Algebra O K]
    [IsFractionRing O K] [IsScalarTower ℂ O K]
    (_ : Function.Surjective (algebraMap ℂ (ResidueField O))) (x : R →+* K),
    HasUniformizerDerivations O K ∧ HasStableLattice O (fun D v =>
      D ∘ v + (∑ i, D (x (t i)) • (A i).map x) *ᵥ v)

/-- Backing: regular singularity for all framed families. -/
def FamilyRegularity : Prop :=
  ∀ {ι n : Type} [Fintype ι] [DecidableEq n] [Fintype n] {B : RationalPrincipalOpen ι}
    (X : CohomologyFamily B) (e : X.Frame n), HasRegularSingularities B.coordinate (X.connection e)

end OAI.NumberTheory.Transcendence.IteratedPeriods.RegularSingularConnection
