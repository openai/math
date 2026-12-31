module

public import OAI.NumberTheory.Langlands.Reel.Basic
public import OAI.NumberTheory.Langlands.Displacement
public import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Origin of phase at each prime
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]

/-- Choice of origins on the phase circles. -/
structure Origins where
  point : Nat.Primes → PlacePt K
  rational (p) : (point p).rational = (FinPlace.ratEquiv.symm p : Place ℚ)

instance : Nonempty (Origins K) :=
  let h p := PlacePt.place_surjective K (.id ℚ) (FinPlace.ratEquiv.symm p)
  ⟨⟨fun p => (h p).choose, fun p => (h p).choose_spec⟩⟩

variable {K}

/-- Compact displacements at the origins. -/
def Origins.lift (O : Origins K) (p : Nat.Primes) : K :=
  (O.point p).displacement

namespace Reel

variable (C : Reel K)

/-- Motion compatibility and stage goodness. -/
structure Realizes (O : Origins K) : Prop where
  lift : C.lift = O.lift
  good {p} (hp : p ∈ C.good) (k : ℕ) :
    goodPrime K (FinPlace.ratEquiv.symm p) (C.q k).kernel

end Reel
end OAI.NumberTheory.Langlands
