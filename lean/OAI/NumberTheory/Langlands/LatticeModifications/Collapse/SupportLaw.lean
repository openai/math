module

public import OAI.NumberTheory.Langlands.TriCat.AddOn
public import OAI.NumberTheory.Langlands.Euler.Core
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab

/-!
# Rules for supported measurements

This file abstracts two consequences of support subdivision. They will be
used in the geometric prescriptions for measurements.

* `SupportLaw`: two-set cover glues additive functions on the support;
  the `TriCat.Glue` condition is the criterion we use for that.
* `ReadLaw`: identities of differential operations on a support pass,
  after multiplication by a line factor, from the smaller support.

These are properties, **not** axioms. The `Lift` formalism elsewhere
in this directory is for proving them on actual categories of interest.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse
open CategoryTheory Limits
open Lab MvPolynomial

variable {E : Type} [AddCommMonoid E]

/-- Domination of effective divisors. -/
def Dom (d e : E) := ∃ (n : ℕ) (f : E), d + f = n • e

/-- Joint supports; more generally simultaneous conditions.
Use lists so an additional condition is a definitional conjunction. -/
def Joint {X E : Type} (S : E → X → Prop) : List E → X → Prop
  | [], _ => True
  | d :: r, x => S d x ∧ Joint S r x

/-- Rules for a family of support predicates. -/
structure SupportLaw (D : TriCat.{0}) (S : E → D → Prop) : Prop where
  zero {X} : S 0 X → IsZero X
  stable (d) : D.Stable (S d)
  mono {d e} : Dom d e → S d ≤ S e
  glue (r : List E) (d e) :
    D.Glue (Joint S ((d + e) :: r)) (Joint S (d :: r)) (Joint S (e :: r))

/-- Rules for reading the Euler polynomial on supports.
`v d` is the label vector of the **relaxation** direction. -/
structure ReadLaw (D : TriCat.{0}) (S : E → D → Prop) {ι : Type} [Finite ι]
    (v : E → ι → ℝ) (χ : D → MvPolynomial ι ℂ) : Prop extends SupportLaw D S where
  add {X Y Z} : D.ext X Y Z → χ Y = χ X + χ Z
  factor (r : List E) (d : E) (A : MvPolynomial ι ℂ)
    (h : ∀ X, Joint S (d :: r) X → Euler.diff A (χ X) = 0) :
    ∀ X, Joint S r X → Euler.diff (Euler.dir (rc (v d)) * A) (χ X) = 0

end OAI.NumberTheory.Langlands.LatticeModifications.Collapse
