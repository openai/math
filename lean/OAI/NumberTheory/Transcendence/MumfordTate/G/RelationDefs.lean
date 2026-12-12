module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.CoreDefs
public import OAI.NumberTheory.Transcendence.Groups.RSys.EquationDefs

/-!
# Relations by Hodge tensors

Definitions for the equations conclusion of paper 1, G(iv).
See `Groups.RSys.EquationDefs` for the polynomial conventions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open Matrix MumfordTate

variable {K : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]
variable (X : Sys K n)

/-- A rational Hodge tensor in a tensor construction. -/
def IsHodgeTensor (e : TensorExpr) (v : e.idx n → ℂ) : Prop :=
  ∃ M, (X.eval e).HasMHS RI.hod M ∧ M.IsHodge v

/-- Comparison solutions according to Hodge tensors and their de Rham images. -/
def hodgeTensorSolutions : Set (GL n ℂ) :=
  tensorSolutions X.P X.IsHodgeTensor

/-- Ideal of equations imposing on Hodge tensors their prescribed de Rham images.
Includes GL relations via zero tensor. -/
def hodgeTensorIdeal : Ideal (MvPolynomial (Bool × n × n) qbar) :=
  Ideal.span (tensorEquations qbar X.P X.IsHodgeTensor)

/-- The full tensor-equations assertion (for a system containing Tate). -/
structure TensorRelations : Prop where
  algebraic {e} {v} (hv : X.IsHodgeTensor e v) :
    IsRationalPoint qbar ((X.eval e).P.val *ᵥ v)
  locus : X.hodgeTensorSolutions = zClosureOver qbar {X.P}
  ideal : X.hodgeTensorIdeal = GLRelations qbar {X.P}
  polynomial {e} {v} (hv : X.IsHodgeTensor e v) (i : e.idx n) :
    ∃ p ∈ X.hodgeTensorIdeal, ∀ g : GL n ℂ, MvPolynomial.aeval (glEntries g) p =
      ((e.eval g).val *ᵥ v) i - ((X.eval e).P.val *ᵥ v) i

/-- Adjoin one more coordinate, for Tate. -/
def adjoinTateCoords (n : Type) :
    MvPolynomial (Bool × n × n) qbar →ₐ[qbar]
      MvPolynomial (Bool × (n ⊕ Unit) × (n ⊕ Unit)) qbar :=
  MvPolynomial.rename fun t => (t.1, .inl t.2.1, .inl t.2.2)

/-- The equations conclusion, including projection and elimination. -/
structure Relations (t : Sys K Unit) : Prop where
  adjoin : (X.sum t).TensorRelations
  projects {g} (hg : g ∈ (X.sum t).hodgeTensorSolutions) :
    ∃ a ∈ zClosureOver qbar {X.P}, ∃ b, g = glSum (a, b)
  lifts {a} (ha : a ∈ zClosureOver qbar {X.P}) :
    ∃ b, glSum (a, b) ∈ (X.sum t).hodgeTensorSolutions
  elimination :
    (X.sum t).hodgeTensorIdeal.comap (adjoinTateCoords n) = GLRelations qbar {X.P}

end OAI.NumberTheory.Transcendence.Groups.RSys
