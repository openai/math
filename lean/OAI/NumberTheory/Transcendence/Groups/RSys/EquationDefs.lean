module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Defs
public import OAI.NumberTheory.Transcendence.Groups.Group.Relations

/-!
# Tensor equations

Write GL in matrix and inverse-matrix coordinates. Consider equations specifying
where certain tensors are sent, given that the equations have a (complex) solution
and both the tensors and their prescribed images are rational over the field in question.

Interface for the fact that these equations actually generate the ideal of relations of
the solution set — by Cartier's theorem in characteristic zero.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

variable {n : Type} [DecidableEq n] [Fintype n]

/-- Polynomials representing equations for sending tensors to the same images as
under a given solution. Note this incorporates **all** relations of GL, provided we
include the zero tensor on the unit. -/
def tensorEquations (K : Type*) [CommRing K] [Algebra K ℂ]
    (P : GL n ℂ) (D : ∀ e : TensorExpr, (e.idx n → ℂ) → Prop) :
    Set (MvPolynomial (Bool × n × n) K) :=
  {p | ∃ e v, D e v ∧ ∃ i, ∀ g : GL n ℂ, MvPolynomial.aeval (glEntries g) p =
    ((e.eval g).val *ᵥ v) i - ((e.eval P).val *ᵥ v) i}

/-- Solutions of tensor equations. -/
def tensorSolutions (P : GL n ℂ) (D : ∀ e : TensorExpr, (e.idx n → ℂ) → Prop) :
    Set (GL n ℂ) :=
  {g | ∀ e v, D e v → (e.eval g).val *ᵥ v = (e.eval P).val *ᵥ v}

/-- Tensor equations give generators of the ideal. -/
class TensorEquationTheorem : Prop where
  span {n : Type} [DecidableEq n] [Fintype n]
    (K : Type) [Field K] [Algebra K ℂ] (P : GL n ℂ)
    (D : ∀ e : TensorExpr, (e.idx n → ℂ) → Prop) (hz : D .one 0)
    (hr : ∀ e v, D e v →
      IsRationalPoint K v ∧ IsRationalPoint K ((e.eval P).val *ᵥ v)) :
    Ideal.span (tensorEquations K P D) = GLRelations K (tensorSolutions P D)
  exists_poly {n : Type} [DecidableEq n] [Fintype n]
    (K : Type) [Field K] [Algebra K ℂ] (e : TensorExpr) (v w : e.idx n → ℂ)
    (hv : IsRationalPoint K v) (hw : IsRationalPoint K w) (i : e.idx n) :
    ∃ p : MvPolynomial (Bool × n × n) K, ∀ g : GL n ℂ,
      MvPolynomial.aeval (glEntries g) p = ((e.eval g).val *ᵥ v) i - w i

end OAI.NumberTheory.Transcendence.Groups
