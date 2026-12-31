module

public import OAI.NumberTheory.Langlands.WireSys.HorizontalHeight
public import OAI.NumberTheory.Langlands.ED.WidthReal
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.Translate

/-!
# Height facts in terms of degrees

A package of statements for Paper 2, the beginning of the Height Space
Theorem (`fc:main:harmonic`):
the Hilbert space realizes the specified pairing, and has the action
specified by moving families. Used at each Lie level, and in particular
for slot transforms.

* `Family` below = elliptic family of positive base rank. Encoded via
  restriction to lines (`IsPencil` on all widths).
* `Product` = a joint family whose values at split widths are naturally
  the tensor products. Existence. Pairing formula uses ANY such product.
* `U.hvec` is complex-linear in the row, so in particular intertwines
  multiplication by i. Invariant under natural isomorphism of families.
  `U.height` with the Hilbert structure from a closed subspace.
* `pairing`: realizes the pairing on Gaussian rational marked families
  (hence positive semidefinite).
* `dense`: in fact already density of **individual** one-variable,
  mark 1 vectors. Thus `U.height` is a Hilbert completion.
* Action is bundled strongly continuous unitary left. The manuscript's
  right-action operator for z is `ρ` of the inverse of z.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.HeightFacts

open CategoryTheory.Langlands

open ED ArithmeticIntersections
open scoped InnerProductSpace

variable [Division] {R : Arith} {d e : Type} [Fintype d] [Fintype e]

/-- Degree difference of a Gaussian rational mark, divided by base rank. -/
def q (A : Diagram d R.B) (x : d → GaussRat) : ℝ :=
  (bdeg (A (Width.sq x)) - bdeg (A 0)) / brank (A 0)

abbrev Family (s : Scalar R) (A : Diagram d R.B) := s.Horizontal A
def Product (s : Scalar R) (A : Diagram d R.B) (B : Diagram e R.B)
    (X : Diagram (d ⊕ e) R.B) : Prop :=
  Family s X ∧ Nonempty (Splitting (tensorBi R.B) Set.univ Set.univ A B X)

variable [R.NeutralTensor]

section

variable (U : R.wires.Sub) (s : Scalar R) (c : Bool)
abbrev Diag (d : Type) [Fintype d] := Diagram d (U.horiz c).R.B
local notation "D" => Diag U c
local notation "t" => U.scalar s c
local notation "v" => U.hvec s c

structure Hilbert : Prop where
  scalar : (t).Valid
  effective : (t).target.Effective
  product {d e : Type} [Fintype d] [Fintype e] {A : D d} {B : D e} :
    Family t A → Family t B → ∃ X, Product t A B X
  iso {d : Type} [Fintype d] {A B : D d} :
    Family t A → Family t B → A.IsoOn B Set.univ → ∀ x, v A x = v B x
  pairing {d e : Type} [Fintype d] [Fintype e] {A : D d} {B : D e} {X} :
    Family t A → Family t B → Product t A B X →
    ∀ x y, (⟪v A (GaussRat.toComplex ∘ x), v B (GaussRat.toComplex ∘ y)⟫_ℂ).re =
      (q X (Sum.elim x y) - q A x - q B y) / 2
  dense : Dense {u : U.height s c | ∃ A : D Unit, Family t A ∧ u = v A 1}
  defect {d : Type} [Fintype d] {A : D d} {X} :
    Family t A → Product t A A X →
    ∀ x, q A x - ‖v A (GaussRat.toComplex ∘ x)‖^2 = q X (Sum.elim x (-x)) / 2
end

structure Holds {G : Type} [Group G] [TopologicalSpace G]
    (D : R.wires.SubRightAct (TimeGroup G)) (s : Scalar R) (c : Bool) : Prop
    extends Hilbert D.sub s c where
  valid : (D.sub.horiz c).Valid c
  translate : D.TranslateLaw c
  moves {d : Type} [Fintype d] {A : Diagram d (D.sub.horiz c).R.B} :
    Family (D.sub.scalar s c) A →
    ∀ z, Family (D.sub.scalar s c) (A.post (D.translate c z).bundleAF)
  action : D.HeightAction s c (D.heightAct s c)

end OAI.NumberTheory.Langlands.FundamentalCurve.HeightFacts
