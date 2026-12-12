module

public import OAI.NumberTheory.Transcendence.Geo.Point.SFT
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Names for points of a finite type scheme

Part of the effective algebraic geometry library supporting Paper 1 §A.
This file is just definitions; in particular the representation of the
algorithm's inputs doesn't depend on its proofs.

For computations with schemes of finite type over a computable noetherian
ring, it's convenient to have presentations of *the schemes themselves*,
not to have to change them to a particular isomorphic model. This lets one
prove that a certain search terminates by using ineffective theorems
directly, e.g. to search for somewhere to use resolution of singularities.

We work with Mathlib schemes and coordinatize their points with values in
local rings, allowing nilpotents. The key idea is to store relations on
points as **coherent formulas on tuples**. This allows for a great deal of
symbolic computation without requiring any particular normal forms:
inequivalent syntax denoting the same thing is fine.

* `PP.Expr R ι` is an existential polynomial formula (disjunctions allowed)
  with free variables indexed by `ι`.
* `AGFrame X` is our presentation data for `X`: names points by tuples,
  e.g. coordinates on a finite affine atlas. All we require is that this
  naming relation be coherent (defined by `PP.Expr`) on every affine chart.
* `DSch R` packages a separated scheme of finite type over R, together with
  an `AGFrame`.

In actual computations we don't encode the points of the scheme, nor do we
need to encode its affine charts in a normalized or unique way. The *data*
used by an algorithm are the arity of the frame along with a coherent
formula describing the kernel of the naming relation
(`AGFrame.ker`). Similarly a morphism can be input by a coherent
formula for its graph (`AGFrame.graph`).
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective

namespace PP

/-- Existential conjunctions of polynomial equations. The natural number is
the number of existentially bound variables in the clause. -/
abbrev Clause (R ι : Type) [CommRing R] :=
  Σ n : ℕ, List (MvPolynomial (ι ⊕ Fin n) R)

/-- Disjunction of primitive positive formulas about R-algebras.
The free variables are indexed by `ι`. -/
abbrev Expr (R ι : Type) [CommRing R] := List (Clause R ι)

variable {R ι A : Type} [CommRing R] [CommRing A]

def clauseHolds (c : Clause R ι) (ρ : R →+* A) (a : ι → A) : Prop :=
  ∃ w : Fin c.1 → A, ∀ p ∈ c.2, MvPolynomial.eval₂ ρ (Sum.elim a w) p = 0

/-- Semantics (on arbitrary R-algebras, not just local ones). -/
def holds (e : Expr R ι) (ρ : R →+* A) (a : ι → A) : Prop :=
  ∃ c ∈ e, clauseHolds c ρ a

/-- Predicate on tuples indexed by `ι`, valued in local R-algebras. -/
abbrev Pred (R ι : Type) [CommRing R] : Type 1 :=
  ∀ ⦃A : Type⦄ [CommRing A] [IsLocalRing A], (R →+* A) → (ι → A) → Prop

def Codes (e : Expr R ι) (p : Pred R ι) : Prop :=
  ∀ ⦃B : Type⦄ [CommRing B] [IsLocalRing B] (ρ : R →+* B) a,
     holds e ρ a ↔ p ρ a

/-- The predicate can be expressed by a coherent formula. -/
def Definable (p : Pred R ι) : Prop :=
  ∃ e, Codes e p

end PP

variable {R : Type} [CommRing R]

/-- Points of X with values in local rings, named by tuples.

As we use this for noetherian R it is enough to test coherence on
charts Spec A → X for noetherian A. -/
class AGFrame (X : SchFT R) where
  arity : ℕ
  names : ∀ ⦃A : Type⦄ [CommRing A] [IsLocalRing A],
    (Fin arity → A) → X.X.pt A → Prop
  unique : ∀ ⦃A : Type⦄ [CommRing A] [IsLocalRing A] {a : Fin arity → A}
    {x y : X.X.pt A}, X.π.pt x = X.π.pt y → names a x → names a y → x = y
  exists_name : ∀ ⦃A : Type⦄ [CommRing A] [IsLocalRing A] (x : X.X.pt A), ∃ a, names a x
  definable : ∀ ⦃A : Type⦄ [CommRing A] [IsNoetherianRing A] (x : X.X.pt A),
    PP.Definable (R := A) (fun _ _ _ φ a => names a (x.map φ))

/-- Displayed separated schemes of finite type over R. -/
structure DSch (R : Type) [CommRing R] where
  obj : SchFT R
  [frame : AGFrame obj]

attribute [instance] DSch.frame

instance : Coe (DSch R) (SchFT R) := ⟨DSch.obj⟩

def display (X : SchFT R) [AGFrame X] : DSch R := { obj := X }

namespace AGFrame

abbrev Vars (X : SchFT R) [AGFrame X] := Fin (arity X)

/-- Graph of a morphism on names. -/
def graph {X Y : SchFT R} [AGFrame X] [AGFrame Y] (f : X ⟶ Y) :
    PP.Pred R (Vars X ⊕ Vars Y) :=
  fun A _ _ ρ a => ∃ x : X.X.pt A, X.π.pt x = Sp.pt ρ ∧
    names (a ∘ Sum.inl) x ∧ names (a ∘ Sum.inr) (f.hom.pt x)

/-- Two tuples name the same point. -/
def ker (X : SchFT R) [AGFrame X] : PP.Pred R (Vars X ⊕ Vars X) :=
  graph (𝟙 X)

end AGFrame

end OAI.NumberTheory.Transcendence.Effective
