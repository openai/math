module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Realizes
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.EllipticSpec
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Tate
public import OAI.NumberTheory.Transcendence.Groups.MatrixField

/-!
# Elliptic periods

We express the homology comparisons using `A.Realizes`: homology Betti basis
is a marking of rational periods; homology de Rham basis lives in Lie of
the universal vector extension. See AV re their construction and
identification. A holomorphic period pair is evaluation of a nonzero
algebraic invariant differential on a rational period basis in Lie.

We state the independence assertions (paper 2, cor:elliptic) here as a
function of the field. Also an input for paper 4 explicit independence.
-/

open UpperHalfPlane Matrix AlgebraicGeometry Module

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

open Groups

/-- A period pair of a nonzero algebraic holomorphic differential. We express
this using the algebraic tangent vector where the differential is one.
-/
def PeriodPair (A : AGp (Sp qbar)) (p : Fin 2 → ℂ) : Prop :=
  ∃ v : A.ratLie, v ≠ 0 ∧ ∃ b : Basis (Fin 2) ℚ (A.latticeQ fiber),
    ∀ i, (b i : A.Lie fiber) = p i • A.extend fiber v

/-- Independence assertions on elliptic periods. -/
structure IndependenceOver (F : IntermediateField qbar ℂ) : Prop where
  tate : tatePeriod ∈ F
  det {A} : EllipticCurve A → NonCM A →
    ∀ X : HSys (Fin 2), A.Realizes X →
      ∃ c ∈ qbar, c ≠ 0 ∧ X.P.val.det = c * tatePeriod
  generic {ι : Type} [Finite ι] {A} : Independent (ι := ι) A →
    ∀ X : ι → HSys (Fin 2), (∀ i, (A i).Realizes (X i)) →
      zClosureOver F {fun i => (X i).P} =
        {p | ∀ i, (p i).val.det = (X i).P.val.det}
  period {ι : Type} [Finite ι] {A} : Independent (ι := ι) A →
    ∀ p : ι → Fin 2 → ℂ, (∀ i, PeriodPair (A i) (p i)) →
      AlgebraicIndependent F (Function.uncurry p)
  four {A} : EllipticCurve A → NonCM A →
    ∀ X : HSys (Fin 2), A.Realizes X →
      AlgebraicIndependent qbar (fun ij : Fin 2 × Fin 2 => X.P ij.1 ij.2)
  triple {ι : Type} [Finite ι] {A} : Independent (ι := ι) A →
    ∀ τ : ι → ℍ, (∀ i, j (τ i) = jInvariant (A i)) →
      AlgebraicIndependent F (triples τ)

/-- Interface to Paper 4. -/
class TripleTheory : Prop where
  realizes {A} : EllipticCurve A → ∃ X : HSys (Fin 2), A.Realizes X
  mt {A} : EllipticCurve A → NonCM A →
    ∀ X : HSys (Fin 2), A.Realizes X →
      X.mt id = ⊤ ∧
      ((X.sum hTate).mt id : Set (GL (Fin 2 ⊕ Unit) ℂ)) =
        Set.range (fun g => glSum (g, gl1.symm g.det))
  triple {A} : EllipticCurve A → NonCM A →
    ∀ X : HSys (Fin 2), A.Realizes X →
      ∀ τ, j τ = jInvariant A →
        (τ : ℂ) ∈ matrixField qbar X.P ∧
        j' τ ∈ matrixField qbar X.P ∧ j'' τ ∈ matrixField qbar X.P

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
