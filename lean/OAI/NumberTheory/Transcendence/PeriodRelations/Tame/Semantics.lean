module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Tame.Basic
public import OAI.NumberTheory.Transcendence.Lefschetz.ProbeB
public import OAI.NumberTheory.Transcendence.Geo.SA.QE

/-!
# What does “tame marking” mean?

Backing for `Tame.Sect`, `Tame.BFrame` and `Tame.Step` in
the fixed geometric formats of SEVEN #3. Statement
`MarkingSemantics`: ↔ piecewise flat, where

* “piecewise” is with respect to a finite partition into cells,
  semialgebraic over the real algebraic numbers.
* On each cell, the fiber cohomology really is the local system in
  a direct sense: classes are given on the total space(es), restricted
  to fibers. The restriction maps are isomorphisms over any contractible
  pullback (e.g., contractible neighborhoods). Thus also ordinary
  parallel transport via the same class over a path.
* Even without assuming the restriction map isomorphisms, any
  section which on each piece of a finite semialgebraic cover is
  locally given by such restrictions is tame.

The theorem uses a filter on cells, so that we can refine partitions
simultaneously for finitely many requirements.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Tame

open AlgebraicGeometry Filter Set Topology

namespace Semantics

variable {A : Type} [CommRing A]

abbrev Points (A : Type) [CommRing A] := (Sp A).pt ℂ

/-- Evaluation of coordinates, splitting into real and imaginary. -/
def coords {n : ℕ} (g : Fin n → A) (s : Points A) : Fin n ⊕ Fin n → ℝ :=
  Sum.elim (fun j => (s.toRingHom (g j)).re) (fun j => (s.toRingHom (g j)).im)

/-- Finite Boolean combination of polynomial sign conditions over
real algebraic numbers. -/
def Region {ι : Type} (D : Set (ι → ℝ)) : Prop :=
  Geo.SA.QF (algebraMap (algebraicClosure ℚ ℝ) ℝ) (fun x => x ∈ D)

/-- A semialgebraic cell in chosen coordinates. -/
structure NiceCell {n : ℕ} (g : Fin n → A) (u : Set (Points A)) : Prop where
  image : Region (coords g '' u)
  embedding : IsEmbedding (fun s : u => coords g s)
  cell : ∃ (d : ℕ) (e : u ≃ₜ (Fin d → ℝ)),
    Region (Set.range (fun s : u => Sum.elim (coords g s) (e s)))

variable (X : Cell (SchFT A)) (R : Type) [Ring R] (i : ℤ)

/-- Good for the fiber cohomology of X: cohomology over any contractible
probe restricts isomorphically to the fibers, all coefficients. -/
def Good (u : Set (Points A)) : Prop :=
  ∀ (T : Type) [TopologicalSpace T] [ContractibleSpace T]
    (f : C(T, Points A)), (∀ t, f t ∈ u) →
    ∀ (t : T) (R : Type) [Ring R] (i : ℤ),
      Function.Bijective (X.evB R i f t rfl)

def incl (u : Set (Points A)) : C(u, Points A) :=
  ⟨_, continuous_subtype_val⟩

/-- Restriction of a class from over u. -/
def FromTotal (x : ∀ s, X.HB s R i) (u : Set (Points A)) : Prop :=
  ∃ z, ∀ s : u, X.evB R i (incl u) s rfl z = x s

/-- Locally on u given by restriction. -/
def Locally (x : ∀ s, X.HB s R i) (u : Set (Points A)) : Prop :=
  ∀ s ∈ u, ∃ v ∈ 𝓝[u] s, FromTotal X R i x v

/-- Semialgebraic: sign conditions using finitely many regular functions. -/
def Semi (u : Set (Points A)) : Prop :=
  ∃ (n : ℕ) (g : Fin n → A), ∃ D, Region D ∧ u = coords g ⁻¹' D

/-- On pieces of some finite semialgebraic cover. -/
def OnPieces (P : Set (Points A) → Prop) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (u : ι → Set (Points A)),
    (∀ s, ∃ j, s ∈ u j) ∧ ∀ j, Semi (u j) ∧ P (u j)

variable [Algebra ℚ A]

structure Exact (pieces : Filter (Set (Points A))) : Prop where
  /-- Can realize any eventual property on a finite partition. -/
  realize (P : Set (Points A) → Prop) (h : ∀ᶠ u in pieces, P u) :
    ∃ (ι : Type) (_ : Finite ι) (u : ι → Set (Points A)),
      (∀ s, ∃! j, s ∈ u j) ∧ ∀ j, P (u j)
  generators {n : ℕ} (g : Fin n → A) (hg : Algebra.adjoin ℚ (Set.range g) = ⊤) :
    Function.Injective (coords g)
  coordsExist : ∃ (n : ℕ) (g : Fin n → A), Algebra.adjoin ℚ (Set.range g) = ⊤
  cells {n : ℕ} (g : Fin n → A) (hg : Function.Injective (coords g)) :
    ∀ᶠ u in pieces, NiceCell g u
  contractible : ∀ᶠ u in pieces, Semi u ∧ ContractibleSpace u
  semi_iff {n : ℕ} (g : Fin n → A) (hg : Function.Injective (coords g)) (S) :
    Semi S ↔ Region (coords g '' S)
  refineCell (S : Set (Points A)) (h : Semi S) :
    ∀ᶠ u in pieces, u ⊆ S ∨ u ⊆ Sᶜ

  good (X : Cell (SchFT A)) : ∀ᶠ u in pieces, Good X u

  flat (X : Cell (SchFT A)) (R : Type) [Ring R] (i : ℤ) (x : ∀ s, X.HB s R i) :
    (Sect X id R i x → ∀ᶠ u in pieces, FromTotal X R i x u) ∧
    (Sect X id R i x ↔ OnPieces (Locally X R i x))

  step {α : Type} (f : Points A → α) :
    (Step f → ∀ᶠ u in pieces, ∀ s ∈ u, ∀ t ∈ u, f s = f t) ∧
    (Step f ↔ OnPieces (fun u => ∀ s ∈ u, ∀ᶠ t in 𝓝[u] s, f t = f s))

  /-- Also, integral lattice really is from dividing out torsion:
  exactly torsion killed on passage to the rational module. -/
  torsion (X : Cell (SchFT A)) (i : ℤ) (s : Points A) (x : X.HB s ℤ i) :
    X.castB s i ℤ ℚ x = 0 ↔ ∃ n : ℤ, n ≠ 0 ∧ n • x = 0

end Semantics

def MarkingSemantics : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℚ A] [Algebra.FiniteType ℚ A],
    ∃ pieces : Filter (Set (Semantics.Points A)), Semantics.Exact pieces

end OAI.NumberTheory.Transcendence.PeriodRelations.Tame
