module

public import OAI.NumberTheory.Transcendence.MumfordTate.K.Hypotheses

/-!
# System model of a subcategory of mixed Hodge structures

Adequacy checks for archimedean-only Hodge systems with coefficient field
the algebraic numbers. Such systems are used with their compatible
mixed Hodge structure (the `HasMHS` relation, with unique such structure).

* Morphisms between underlying mixed Hodge structures are **exactly**
  the system morphisms.
* Subobjects are exactly sub mixed Hodge structures.
* One can also lift an abstract monomorphism or epimorphism of mixed
  Hodge structures, without any hypothesis on the new mixed Hodge
  structure: get a system in the category with the given mixed Hodge
  structure. In particular, can transport along any isomorphism.
* Purity of weight w means the usual condition on W.

Thus in working with full tensor subcategories of this category there
is no need to distinguish the system-subcategory formulation from that
in terms of mixed Hodge structures. For instance, for a system X in a
tensor subcategory q and a monomorphism M → X as mixed Hodge structures,
M lifts to a system Y in the category. Any such lift in the ambient category
belongs to q by fullness for this morphism and closure under subquotients.
Also it does not matter which lift is used to talk about the period ring:
any two are isomorphic so the comparison matrix is well-defined up to
rational/algebraic change of frames.

See also general mixed Hodge theory for systems, especially the
compatibility of tensor operations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.RSys.Pred

open Function (Injective Surjective)

/-- Checks of interpreting the given category of systems as a full tensor
subcategory of mixed Hodge structures. -/
structure HInterpretation (p : Pred qbar HT) : Prop extends HCategory p where
  unique ⦃n : Type⦄ [DecidableEq n] [Fintype n]
    ⦃X : HSys n⦄ : p X → ∃! M, X.HasMHS id M
  matches_mhs ⦃n : Type⦄ [DecidableEq n] [Fintype n]
    ⦃X : HSys n⦄ ⦃M : MHS n⦄ (_ : p X) (_ : X.HasMHS id M) :
    X.W id = M.W ∧ X.F id = M.F ∧ X.group = M.mt
  purity ⦃n : Type⦄ [DecidableEq n] [Fintype n]
    ⦃X : HSys n⦄ ⦃M : MHS n⦄ (_ : p X) (_ : X.HasMHS id M)
    (w : ℤ) : X.PureWeight id w ↔ M.W (w-1) = ⊥ ∧ M.W w = ⊤
  hom ⦃n : Type⦄ [DecidableEq n] [Fintype n]
    ⦃X : HSys n⦄ ⦃M : MHS n⦄ (_ : p X) (_ : X.HasMHS id M)
    ⦃m : Type⦄ [DecidableEq m] [Fintype m]
    ⦃Y : HSys m⦄ ⦃N : MHS m⦄ (_ : p Y) (_ : Y.HasMHS id N)
    (f : Matrix m n ℂ) : X.IsHom Y f ↔ M.IsHom N f
  sub ⦃n : Type⦄ [DecidableEq n] [Fintype n]
    ⦃X : HSys n⦄ ⦃M : MHS n⦄ (_ : p X) (_ : X.HasMHS id M)
    (S : Submodule ℂ (n → ℂ)) : X.IsSub S ↔ M.IsSub S
  lift_mono ⦃n : Type⦄ [DecidableEq n] [Fintype n]
    ⦃X : HSys n⦄ ⦃M : MHS n⦄ (_ : p X) (_ : X.HasMHS id M)
    ⦃m : Type⦄ [DecidableEq m] [Fintype m]
    ⦃N : MHS m⦄ ⦃f : Matrix n m ℂ⦄ :
    N.IsHom M f → Injective f.mulVec →
      ∃ Y : HSys m, p Y ∧ Y.HasMHS id N ∧ Y.IsHom X f
  lift_epi ⦃n : Type⦄ [DecidableEq n] [Fintype n]
    ⦃X : HSys n⦄ ⦃M : MHS n⦄ (_ : p X) (_ : X.HasMHS id M)
    ⦃m : Type⦄ [DecidableEq m] [Fintype m]
    ⦃N : MHS m⦄ ⦃f : Matrix m n ℂ⦄ :
    M.IsHom N f → Surjective f.mulVec →
      ∃ Y : HSys m, p Y ∧ Y.HasMHS id N ∧ X.IsHom Y f

end OAI.NumberTheory.Transcendence.Groups.RSys.Pred
