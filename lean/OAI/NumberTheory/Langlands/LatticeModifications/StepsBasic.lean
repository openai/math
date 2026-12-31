module

public import OAI.NumberTheory.Langlands.Change
public import OAI.NumberTheory.Langlands.QuotientPoint

/-!
# Elementary lattice modifications

Terminology as in §2.1, with arbitrary step rank as in §4.1. Here we
present the ambient module over `R[1/z]` minimally as an `R`-module on
which `z` acts invertibly. The lattice condition includes constant rank,
as is automatic when the ambient has constant rank `n` and `z` is regular.
`Leg z π` allows using any ring realizing the quotient presentation,
e.g. a residue field.

`IsModification` expresses the step relation; in the manuscript both
arguments are also required separately to be lattices.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {R B : Type} [CommRing R] [CommRing B]
variable {V : Type} [AddCommGroup V] [Module R V]

/-- An effective Cartier divisor with chosen regular equation. -/
structure Leg (z : R) (π : R →+* B) : Prop where
  regular : IsRegular z
  surjective : Function.Surjective π
  kernel : ∀ a, π a = 0 ↔ z ∣ a

/-- A finite locally free `R`-lattice of rank `n`. -/
structure IsLattice (z : R) (n : ℕ) (L : Submodule R V) : Prop where
  invertible : Function.Bijective (fun x : V ↦ z • x)
  hasRank : HasRank R L n
  spans : ∀ x : V, ∃ k : ℕ, z ^ k • x ∈ L

/-- The image of `M ∩ L` in `L/zL`. -/
noncomputable def stepKernel (π : R →+* B) (L M : Submodule R V) :
    Submodule B (Change π L) :=
  spanMap (toChange π L) (M.comap L.subtype)

/-- A downward elementary modification of rank `r`, not including
that the modules are lattices. -/
structure IsModification (z : R) (π : R →+* B) (r : ℕ) (L M : Submodule R V) : Prop where
  le : M ≤ L
  smul_mem : ∀ ⦃x : V⦄, x ∈ L → z • x ∈ M
  hasRank : HasRank B (Change π L ⧸ stepKernel π L M) r

variable {z : R} {π : R →+* B} {r : ℕ} {L M : Submodule R V}

/-- The corresponding quotient bundle of `L/zL`. -/
noncomputable def IsModification.point (h : IsModification z π r L M) :
    QuotientPoint B (Change π L) r :=
  ⟨_, h.hasRank⟩

/-- Construct a downward modification by taking the kernel of
a quotient of `L/zL`. -/
noncomputable def modify (x : QuotientPoint B (Change π L) r) : Submodule R V :=
  (x.kernel.comap (toChange π L)).map L.subtype

end OAI.NumberTheory.Langlands.LatticeModifications
