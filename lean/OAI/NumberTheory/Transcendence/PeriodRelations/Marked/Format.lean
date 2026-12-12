module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.Template
public import OAI.NumberTheory.Transcendence.PeriodRelations.External.AlgebraicNumbers

/-!
# Fixed geometric formats with marked coordinates

External specifications of algorithms for SEVEN paper 3.

`Format` consists of finitely many strata. On each: a family of
cells (in particular covers the pairs/schemes of the paper), with
tame integral Betti and algebraic de Rham markings, Tate objects
and tensor constructions: see `Template`. The strata come with
coordinates, jointly separating (injective on the union).
Ranks may jump.

An `F.Input K` is simply a parameter point in the number field
`K`. Encoded by **only its coordinates**; no stratum label or
derived data needed. So if originally one affine parameter scheme
and then an algebraic stratification, one can use the **original**
coordinates.

Given this input we can talk about the full system in marked
coordinates. Then all groups, torsors etc. refer to those coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Marked

/-- Geometric format with markings. -/
structure Format where
  (arity : ℕ)
  (Stratum : Type)
  [finite : Fintype Stratum]
  A : Stratum → BaseQ
  x : (i : Stratum) → Fin arity → A i
  separates :
    Function.Injective (fun p : Σ i, A i →+* ℂ =>
      fun j => p.2 (x p.1 j))
  dim : Stratum → ℕ
  family : (i : Stratum) → Template (A i) (Fin (dim i))

namespace Format

attribute [instance] finite

variable (F : Format)

/-- A bound on ranks determined by the format alone. -/
def bound : ℕ := Finset.univ.sup F.dim

/-- Input point in an embedded number field. -/
structure Input (K : IntermediateField ℚ ℂ) where
  stratum : F.Stratum
  t : F.A stratum →+* K

namespace Input

variable {F} {K : IntermediateField ℚ ℂ} (p : F.Input K)

/-- The input coordinates. -/
def coords : Fin F.arity → K :=
  fun j => p.t (F.x p.stratum j)

open External in
/-- Coordinates in power basis, given the generator θ separately. -/
def token (θ : ℂ) : Token :=
  array (fun j => coord θ (p.coords j))

def rank : ℕ := F.dim p.stratum

lemma rank_le : p.rank ≤ F.bound :=
  Finset.le_sup (f := F.dim) (Finset.mem_univ _)

/-- The full realization system, in the given markings. -/
def sys : MumfordTate.Sys K (Fin p.rank) :=
  (F.family p.stratum).eval p.t

end Input

end Format

end OAI.NumberTheory.Transcendence.PeriodRelations.Marked
