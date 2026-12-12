module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Geometry.Ball.Basic
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.Analysis.Normed.Group.Quotient

/-!
# Strict affinoid algebras and their domains

A presentation consists of a quotient of a finite-variable Tate algebra over
a complete ultrametric field. Its points are maximal ideals. The definition of
an affinoid domain uses the universal property on all strict affinoid tests,
and analytic dimension is the supremum of the dimensions of such domains.
-/

@[expose] public section

noncomputable section
universe u v w

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Geometry.Domain

open TateAlgebra

variable (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]

/-- Presented affinoid. -/
structure Aff where
  vars : Type
  [fin : Finite vars]
  rel : Ideal (Ball vars K)

attribute [instance] Aff.fin

variable {K}

/-- Coordinate ring. -/
abbrev Aff.R (A : Aff K) := Ball A.vars K ⧸ A.rel

def Aff.coord (A : Aff K) (i : A.vars) : A.R :=
  Ideal.Quotient.mk _ (T.X i)

variable {A B : Aff K}

/-- Value at a point. Used at maximal ideals: the residue field will
be finite-dimensional and this is the unique extending norm. -/
def size (m : Ideal A.R) (x : A.R) : ℝ :=
  spectralValue (minpoly K (Ideal.Quotient.mk m x))

/-- The map takes values in the indicated set. -/
def Lands (f : A.R →ₐ[K] B.R) (U : Set (Ideal A.R)) : Prop :=
  ∀ n : Ideal B.R, n.IsMaximal → Ideal.comap f n ∈ U

/-- A map exhibiting U as an affinoid domain: the universal property
on test affinoids. -/
structure IsDomainMap (f : A.R →ₐ[K] B.R) (U : Set (Ideal A.R)) : Prop where
  maximal : ∀ m ∈ U, m.IsMaximal
  lands : Lands f U
  lift : ∀ (C : Aff K) (g : A.R →ₐ[K] C.R), Lands g U →
    ∃! h : B.R →ₐ[K] C.R, h.comp f = g

/-- Dimension via all affinoid domains contained in U. -/
def analyticDim (U : Set (Ideal A.R)) : WithBot ℕ∞ :=
  ⨆ D : Set (Ideal A.R), ⨆ (_ : D ⊆ U),
    ⨆ B : Aff K, ⨆ f : A.R →ₐ[K] B.R,
      ⨆ (_ : IsDomainMap f D), ringKrullDim B.R

section Box

variable (A) (box : OpenBox A.vars K)

/-- Strict locus in A. -/
def piece : Set (Ideal A.R) :=
  {m | m.IsMaximal ∧ ∀ i, size m
    (A.coord i - algebraMap K _ (box.center.val i)) < box.radius i}

variable (s : Point A.vars K)

def legal : Prop :=
  ∀ i, s.val i ≠ 0 ∧ ‖s.val i‖ < box.radius i

def closedBox : Set (Ideal A.R) :=
  {m | m.IsMaximal ∧ ∀ i, size m
    (A.coord i - algebraMap K _ (box.center.val i)) ≤ ‖s.val i‖}

variable [CompleteSpace K]

/-- Closed chart with coordinates via x = c + s t. -/
def chart : Aff K where
  vars := A.vars
  rel := A.rel.map (Ball.restrict box.center s)

/-- Check affine pullback exhibits each closed subbox as an affinoid
domain. -/
def AffinePullback : Prop :=
  ∃ f : A.R →ₐ[K] (chart A box s).R,
    (∀ g, f (Ideal.Quotient.mk A.rel g) =
      Ideal.Quotient.mk (chart A box s).rel (Ball.restrict box.center s g)) ∧
    IsDomainMap f (closedBox A box s)

/-- Along with the dimension comparison we check the charts form
a cover. Includes admissibility in a strong form: on pulling back along
any affinoid map into the open piece, **one** chart suffices. -/
structure BoxCheck : Prop where
  subdomains : ∀ s, legal A box s →
    closedBox A box s ⊆ piece A box ∧ AffinePullback A box s
  cover : ∀ m ∈ piece A box, ∃ s, legal A box s ∧ m ∈ closedBox A box s
  admissible : ∀ (C : Aff K) (g : A.R →ₐ[K] C.R), Lands g (piece A box) →
    ∃ s, legal A box s ∧ Lands g (closedBox A box s)
  dimension : box.dim A.rel = analyticDim (piece A box)

end Box

/-! ### Additional corroborations -/

section Checks

variable (A)

/-- Realization of size by extension-valued points. -/
def SizeRealization (m : Ideal A.R) : Prop :=
  ∃ (E : Type u) (_ : NormedField E) (_ : NormedAlgebra K E)
    (_ : FiniteDimensional K E) (q : A.R →ₐ[K] E),
    RingHom.ker q = m ∧ Function.Surjective q ∧
      ∀ x, size m x = ‖q x‖

variable [CompleteSpace K]

/-- Correspondence with K-valued zeros. -/
def Represents (q : A.R →ₐ[K] K) (x : Point A.vars K) : Prop :=
  (∀ i, q (A.coord i) = x.val i) ∧
    ∀ g, q (Ideal.Quotient.mk _ g) = x.eval g

/-- Checks on the affine conventions used above, including that the morphisms
are automatically continuous.
-/
structure AffCheck : Prop where
  closed : IsClosed (A.rel : Set (Ball A.vars K))
  hausdorff : T2Space A.R
  complete : CompleteSpace A.R
  ultra : IsUltrametricDist A.R
  mul_bound : ∀ x y : A.R, ‖x * y‖ ≤ ‖x‖ * ‖y‖
  smul_norm : ∀ (c : K) (x : A.R), ‖c • x‖ = ‖c‖ * ‖x‖
  residue : ∀ m : Ideal A.R, m.IsMaximal → FiniteDimensional K (A.R ⧸ m)
  size_realization : ∀ m : Ideal A.R, m.IsMaximal → SizeRealization A m
  max_of_algHom : ∀ (E : Type v) [NormedField E] [NormedAlgebra K E]
    [FiniteDimensional K E] (q : A.R →ₐ[K] E),
    (RingHom.ker q).IsMaximal ∧ Continuous q ∧
    ∀ x, size (RingHom.ker q) x = ‖q x‖
  rational : ∀ q : A.R →ₐ[K] K, ∃! x : Point A.vars K,
    x ∈ Zeros A.rel ∧ Represents A q x
  eval : ∀ x ∈ Zeros A.rel, ∃! q, Represents A q x
  coord_bound : ∀ m : Ideal A.R, m.IsMaximal → ∀ i, size m (A.coord i) ≤ 1
  continuous : ∀ (B : Aff K) (f : A.R →ₐ[K] B.R), Continuous f
  max_comap : ∀ (B : Aff K) (f : A.R →ₐ[K] B.R) (n : Ideal B.R),
    n.IsMaximal → (Ideal.comap f n).IsMaximal
  domain_image : ∀ (B : Aff K) (f : A.R →ₐ[K] B.R) (D : Set (Ideal A.R)),
    IsDomainMap f D → ∀ m ∈ D, ∃! n : Ideal B.R, n.IsMaximal ∧ Ideal.comap f n = m
  polydisc : ∀ (ι : Type) [Finite ι] (a : ι → A.R),
    (∀ m : Ideal A.R, m.IsMaximal → ∀ i, size m (a i) ≤ 1) →
    ∃! f : Ball ι K →ₐ[K] A.R, ∀ i, f (T.X i) = a i

end Checks

section BaseChange

variable (A) (L : Type v) [NontriviallyNormedField L]
  [IsUltrametricDist L] [NormedAlgebra K L]

/-- Base change via coefficient extension. -/
def Aff.base : Aff L where
  vars := A.vars
  rel := A.rel.map (Ball.extend L)

/-- Cross-field algebra map commuting with scalars.
Using ring homomorphisms for lighter notation. -/
def Over {C : Type*} [CommRing C] [Algebra L C] (f : A.R →+* C) : Prop :=
  ∀ x : K, f (algebraMap K _ x) = algebraMap L _ (algebraMap K L x)

/-- Check that coefficient extension has the universal property
for base change, tested even on general commutative ultrametric Banach algebras.
-/
def BaseCheck : Prop :=
  ∃ f : A.R →+* (A.base L).R,
    (∀ g, f (Ideal.Quotient.mk _ g) =
      Ideal.Quotient.mk (A.base L).rel (Ball.extend L g)) ∧
    Over A L f ∧ Continuous f ∧
    ∀ (C : Type w) [NormedCommRing C] [IsUltrametricDist C]
      [NormedAlgebra L C] [CompleteSpace C] (g : A.R →+* C),
      Over A L g → Continuous g →
        ∃! h : (A.base L).R →ₐ[L] C, Continuous h ∧ h.toRingHom.comp f = g

end BaseChange

def DenseValues (K : Type*) [Norm K] : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a < b → ∃ x : K, a < ‖x‖ ∧ ‖x‖ < b

variable {ι : Type}

def RadiusOK (box : OpenBox ι K) : Prop :=
  ∀ i, box.radius i ≤ 1 → ∃ x : K, ‖x‖ = box.radius i

/-- Domain corroboration. -/
def Checks : Prop :=
  ∀ (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] (A : Aff K),
    AffCheck.{u, v} A ∧
    (∀ (L : Type v) [NontriviallyNormedField L]
        [IsUltrametricDist L] [NormedAlgebra K L] [CompleteSpace L],
      BaseCheck.{u, v, w} A L) ∧
    (DenseValues K → ∀ box : OpenBox A.vars K,
      RadiusOK box → BoxCheck A box)

end OAI.NumberTheory.Transcendence.PadicSchanuel.Geometry.Domain
