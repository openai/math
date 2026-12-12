module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgScheme
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
public import OAI.NumberTheory.Transcendence.Arith.Local.Basic

/-!
# Shafarevich finiteness for complete intersections — definitions

Good CI reduction; finite projective classes; predicate expressing the
first assertion of cor:H-CI from paper 1, at fixed type.

As in the manuscript we allow good CI reduction using the **completed**
local ring. This is an existence hypothesis; in particular good reduction
using the uncompleted local ring suffices (a model over it base changes).
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.CI

open Arith

variable {P : Format} {K : Type} [Field K]

/-- There is a smooth complete-intersection model of the same type over
the local integers (up to projective equivalence on the local generic
fiber). -/
def Eqns.GoodReduction [NumberField K] (f : Eqns P K) (v : FinPlace K) : Prop :=
  ∃ F : Eqns P (Local.integers v.place.Completion),
    F.Good ∧ (f.map (algebraMap K v.place.Completion)).ProjEquiv (F.map (algebraMap _ _))

/-- Only finitely many classes up to projective equivalence over K. -/
def Format.FiniteClasses (P : Format) (D : Eqns P K → Prop) : Prop :=
  ∃ s : Set (Eqns P K), s.Finite ∧ ∀ f, D f → ∃ g ∈ s, f.ProjEquiv g

/-- Shafarevich finiteness. -/
def Format.Shafarevich (P : Format) (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ S : Set (FinPlace K), S.Finite →
    P.FiniteClasses (fun f => f.Good ∧ ∀ v ∉ S, f.GoodReduction v)

end OAI.NumberTheory.Transcendence.MumfordTate.H.CI
