module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Determinant
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Coefficient

/-!
# Witt transfer to cotangent tensors

We state the production of cotangent tensors by Witt transfer. This needs no
assumption corresponding to log general type. Instead we keep track of
the log-canonical twist via Jacobians.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer

open Module MvPolynomial KaehlerDifferential

/-- Cotangent tensor as polynomial on finitely many velocity slots.
This changes its coefficients from basis b to e. -/
def inBasis {G J M Slots : Type} [Field G] [Fintype J]
    [AddCommGroup M] [Module G M] (b e : Basis J G M) :
    MvPolynomial (Slots × J) G →ₐ[G] MvPolynomial (Slots × J) G :=
  aeval fun (s, i) => ∑ j, C (e.repr (b i) j) * X (s, j)

/-- Generic target presentation (no models):
a `k`-field `F` with pilot coordinates `t` and a list of log differential frames. -/
structure TargetData (k F I A : Type) [Field k] [Field F] [Algebra k F]
    [Fintype I] [DecidableEq I] where
  t : I → F
  b : Basis I F Ω[F⁄k]
  hb : ∀ i, b i = D k F (t i)
  f : A → I → F
  hf : ∀ a i, f a i ≠ 0
  hne : ∀ a, (Matrix.of fun i j => b.coord j (D k F (f a i)) / f a i).det ≠ 0

variable {k F I A : Type} [Field k] [Field F] [Algebra k F]
    [Fintype I] [DecidableEq I]

def TargetData.jac (X : TargetData k F I A) (a : A) : F :=
  (Matrix.of fun i j => X.b.coord j (D k F (X.f a i)) / X.f a i).det

/-- Partial evaluation of the target at the generic point of a source. -/
structure Eval (k F G : Type) [Field k] [Field F] [Field G] [Algebra k F] [Algebra k G] where
  R : Subalgebra k F
  p : R →ₐ[k] G
  g : F → G
  agree : ∀ x : R, g x = p x

variable {G : Type} [Field G] [Algebra k G]

def Eval.Good (v : Eval k F G) (D : Finset F) : Prop :=
  ∀ x ∈ D, x ∈ v.R ∧ x⁻¹ ∈ v.R

/-- One source chart with field coordinates x having formally étale coordinate map,
log frame b. -/
structure Chart (k G J : Type) [Field k] [Field G] [Algebra k G] where
  R : Subalgebra k G
  frac : IsFractionRing R G
  x : J → G
  x_mem : ∀ j, x j ∈ R
  etale : letI := (aeval (fun j => (⟨x j, x_mem j⟩ : R)) :
      MvPolynomial J k →ₐ[k] R).toRingHom.toAlgebra
    Algebra.FormallyEtale (MvPolynomial J k) R
  x_ne : ∀ j, x j ≠ 0
  b : Basis J G Ω[G⁄k]
  hb : ∀ j, b j = (x j)⁻¹ • D k G (x j)

variable {J : Type} [Fintype J]

/-- A source chart where target coordinates pull back monomially, with specified
denominator budget. -/
structure Mark (X : TargetData k F I A) (D : Finset F) (v : Eval k F G)
    (c : Chart k G J) where
  a : A
  r : G
  r_mem : r ∈ c.R
  r_ne : r ≠ 0
  clears : ∀ z ∈ D, r * v.g z ∈ c.R
  monomial : ∀ i, ∃ u : G, u ≠ 0 ∧ u ∈ c.R ∧ u⁻¹ ∈ c.R ∧
    ∃ e : J → ℕ, v.g (X.f a i) = u * ∏ j, c.x j ^ e j

/-- Arbitrarily large cotangent tensors with the given budget at all source charts,
up to loss in fixed finitely-generated modules. -/
def Supply {X : TargetData k F I A} {D : Finset F} {v : Eval k F G}
    (L N : ℕ) (b : Basis J G Ω[G⁄k]) {B : Type}
    (c : B → Chart k G J) (m : ∀ i, Mark X D v (c i)) : Prop :=
  ∃ s : Finset G, ∀ T₀ : ℕ, ∃ T ≥ T₀,
    ∃ (Slots : Type) (_ : Fintype Slots) (P : MvPolynomial (Slots × J) G),
      P ≠ 0 ∧ P.totalDegree ≤ N * T ∧
      ∀ i d, (v.g (X.jac (m i).a) ^ L * (m i).r) ^ T *
          coeff d (inBasis b (c i).b P) ∈
        Submodule.span (c i).R (s : Set G)

/--
Witt input at a fixed target.

`D` prescribes finitely many denominators, to be paid for on the source.
`E`, allowed to depend on the tolerance `1 / L`, prescribes the open.
Neither `D`, `E`, nor the degree bound `N` may depend on the source!
-/
def Transfer (X : TargetData k F I A) : Prop :=
  ∃ D : Finset F, ∀ L : ℕ, 0 < L →
    ∃ (E : Finset F) (N : ℕ),
      ∀ {G J B : Type} [Field G] [Algebra k G] [Algebra.EssFiniteType k G]
        [Fintype J] [Fintype B] [Nonempty B]
        (v : Eval k F G), v.Good D → v.Good E →
      ∀ (b : Basis J G Ω[G⁄k]) (c : B → Chart k G J) (m : ∀ i, Mark X D v (c i)),
        Supply L N b c m

def TransferTheorem : Prop :=
  ∀ {k F I A : Type} [Field k] [IsAlgClosed k] [CharZero k]
    [Field F] [Algebra k F] [Algebra.EssFiniteType k F]
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype A] [Nonempty A]
    (X : TargetData k F I A), Transfer X

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer
