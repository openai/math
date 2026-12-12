module

public import OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Increments
public import OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.FrobeniusExtraction
public import OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.TransferCriterion

/-!
# Negative twists on target Witt jets: statement

Our construction for [L, §§2–4], sharing machinery with the theorem A
argument. At the function field of the target
we use finitely many frames. We produce one polynomial in Witt slots
of the pilot coordinates t. It has, in each chart, expressions using:
* the Jacobian factor,
* log-slot polynomials with coefficients of small degree in a fixed list
  of rational functions S.

Thus it lives in a power of minus log canonical up to a small error. The
expressions actually agree on all lifts of the finite-type coordinate
ring k[S] (not only at the generic point). We formulate this on an
ultraproduct so we can use actual ring maps from k[S], without having
to coordinate explicit reductions between modules of this proof.

We also provide the exceptional polynomial for low index. Since the pilot
expression involves only t, no norm/degree estimate for projection
from a general X to affine space is needed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer
open OAI.NumberTheory.ABC.Witt Filter MvPolynomial

variable {k F I A : Type} [Field k] [Field F] [Algebra k F]
  [Fintype I] [DecidableEq I]

/-- An index exception for the pilot P. It has characteristic-zero and
component representatives. Avoiding the first in an independent extension
implies avoiding the second; avoiding the second implies we can move P to
nonzero by low coefficient extraction. -/
structure IndexException (U : UltraDatum k) (m : ℕ)
    (P : ∀ i, WP I (m+1) (U.k' i)) where
  q : MvPolynomial I k
  hq : q ≠ 0
  q' : ∀ i, MvPolynomial I (U.k' i)
  avoids {G : Type} [Field G] [Algebra k G] (E : ExtensionDatum U G)
    (hind : E.Independent) (x : I → G) (hx : aeval x q ≠ 0) :
    ∀ᶠ i in U.u, aeval (E.red i ∘ x) (q' i) ≠ 0
  low : ∀ᶠ i in U.u,
    ∀ {R : Type} [CommRing R] [IsDomain R] [Algebra (U.k' i) R]
      (z : I → W (U.p i) (m+1) R), aeval (fun j => W.base (z j)) (q' i) ≠ 0 →
      ∃ (a : I → W (U.p i) (m+1) (U.k' i)) (d : ℕ), d < U.p i ^ m ∧
        waeval z ((move (P i) a).coeff d) ≠ 0

/-- Functions needed by the chart identities are among the allowed
denominators. -/
structure Covers (X : TargetData k F I A) (S : Finset F) : Prop where
  pilot : ∀ j, X.t j ∈ S
  chart : ∀ a j, X.f a j ∈ S
  inv : ∀ a j, (X.f a j)⁻¹ ∈ S
  jac : ∀ a, X.jac a ∈ S
  jac_inv : ∀ a, (X.jac a)⁻¹ ∈ S

/-- Witt chart certificates for length m+1. Scale D = T p^m; base
coefficients cost ≤ D/B. The other degrees are O(p^m), not necessarily
small. -/
structure Certificate (X : TargetData k F I A) (S : Finset F) (B m T : ℕ)
    (U : UltraDatum k)
    (κ : k →+* Ultrafield U.u (fun i => W (U.p i) (m+1) (U.k' i))) where
  P : ∀ i, WP I (m+1) (U.k' i)
  index : IndexException U m P
  Q : ∀ i, A → MvPolynomial (↥S ⊕ (I × Fin (m+1))) (U.k' i)
  C : ℕ
  degree : ∀ᶠ i in U.u, Deg (wt (U.p i)) (↑(C * U.p i ^ m)) (P i)
  cost : ∀ᶠ i in U.u, ∀ a d, d ∈ (Q i a).support →
    B * Finsupp.weight (Sum.elim (fun _ => 1) (fun _ => 0)) d ≤ T * U.p i ^ m ∧
    Finsupp.weight (Sum.elim (fun _ => 0) (fun j => U.p i ^ j.2.val)) d ≤ C * U.p i ^ m
  identity (R : U.I → Type) [∀ i, CommRing (R i)] [∀ i, Algebra (U.k' i) (R i)]
    (r : ∀ i, F → W (U.p i) (m+1) (R i))
    (S' : Subalgebra k F) (hS : ↑S ⊆ (S' : Set F))
    (φ : S' →+* Ultrafield U.u (fun i => W (U.p i) (m+1) (R i)))
    (hcomm : ∀ x, φ (algebraMap k S' x) =
      Ultrafield.map (fun i => W.map (algebraMap (U.k' i) (R i))) (κ x))
    (hφ : ∀ x : S', Ultrafield.mk (fun i => r i x) = φ x) :
    ∀ᶠ i in U.u, ∀ a,
      W.base (r i (X.jac a)) ^ (T * U.p i ^ m) * waeval (r i ∘ X.t) (P i) =
        aeval (Sum.elim (fun x : ↥S => W.base (r i x))
          (fun j : I × Fin (m+1) =>
            (W.teich (W.base (r i ((X.f a j.1)⁻¹))) * r i (X.f a j.1)).slot j.2))
          (Q i a)

/-- Existence, stated uniformly for the scalar lifts κ. -/
def TwistCertificateTheorem : Prop :=
  ∀ {k F I A : Type} [Field k] [IsAlgClosed k] [CharZero k]
    [Field F] [Algebra k F] [Algebra.EssFiniteType k F]
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype A]
    (X : TargetData k F I A),
    ∃ S : Finset F, Covers X S ∧
      ∀ B : ℕ, ∃ m : ℕ, 0 < m ∧
      ∀ᶠ T in atTop, ∀ U κ, Nonempty (Certificate X S B m T U κ)

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer
