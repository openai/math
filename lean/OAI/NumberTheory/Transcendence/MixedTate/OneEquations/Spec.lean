module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Realizes
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Closed
public import OAI.NumberTheory.Transcendence.Groups.RSys.EquationDefs

/-!
# Hodge equations for the comparison of a 1-motivic system (paper 2)

Complement to genericity for individual systems (`IndividualPeriods`):
describe even the equations in terms of the Mumford–Tate group via Hodge
subspaces — and, for an actual 1-motive, via Hodge tensors *without*
first adjoining Tate.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.OneEquations

open Matrix Groups

variable {n : Type} [DecidableEq n] [Fintype n]

/-- Subspace-transport equation giving a particular polynomial. Use all
Hodge subspaces U of all tensor constructions. -/
def SubspaceEquation (X : HSys n) (M : MHS n)
    (p : MvPolynomial (Bool × n × n) qbar) : Prop :=
  ∃ (e : TensorExpr) (U : Submodule ℂ (e.idx n → ℂ)) (v w : e.idx n → ℂ),
    (M.eval e).IsSub U ∧
    IsRationalPoint ℚ v ∧ v ∈ U ∧
    IsRationalPoint qbar w ∧ (∀ u ∈ (X.eval e).dRSub U, w ⬝ᵥ u = 0) ∧
    ∀ g : GL n ℂ, MvPolynomial.aeval (glEntries g) p = w ⬝ᵥ ((e.eval g).val *ᵥ v)

/-- Hodge equations for this system. -/
structure Equations (X : HSys n) (M : MHS n) : Prop where
  subspace (e U) (h : (M.eval e).IsSub U) :
    DefinedOver qbar (SetLike.coe ((X.eval e).dRSub U))
  tensor (e v) (h : (M.eval e).IsHodge v) :
    IsRationalPoint qbar ((e.eval X.P).val *ᵥ v) ∧
      ∀ g ∈ X.torsor, (e.eval g).val *ᵥ v = (e.eval X.P).val *ᵥ v
  tensor_polynomial (e v) (h : (M.eval e).IsHodge v) (i : e.idx n) :
    ∃ p : MvPolynomial (Bool × n × n) qbar, ∀ g : GL n ℂ,
      MvPolynomial.aeval (glEntries g) p =
        ((e.eval g).val *ᵥ v) i - ((e.eval X.P).val *ᵥ v) i
  solutions (g : GL n ℂ) :
    g ∈ X.torsor ↔ ∀ e U, (M.eval e).IsSub U →
      U.map (e.eval g).val.mulVecLin = (X.eval e).dRSub U
  relation (p) :
    p ∈ GLRelations qbar {X.P} ↔ SubspaceEquation X M p
  mt_subspaces (g : GL n ℂ) :
    g ∈ M.mt ↔ ∀ e U, (M.eval e).IsSub U → MatStable (e.eval g).val U
  mt_tensors (h : M.F 1 = ⊥) (g : GL n ℂ) :
    g ∈ M.mt ↔ ∀ e v, (M.eval e).IsHodge v → (e.eval g).val *ᵥ v = v
  effective : OneMotivicGenerators X → M.F 1 = ⊥
  stronger : M.F 1 = ⊥ →
    tensorSolutions X.P (fun e => (M.eval e).IsHodge) = X.torsor ∧
      Ideal.span (tensorEquations qbar X.P (fun e => (M.eval e).IsHodge)) =
        GLRelations qbar {X.P}

/-- For each 1-motivic system, the equations above at its compatible MHS.
Also records polynomiality of the equations over qbar. -/
structure Theorem : Prop where
  equations {n : Type} [DecidableEq n] [Fintype n] (X : HSys n) :
    IsOneMotivic X → ∀ M : MHS n, X.HasMHS id M → Equations X M
  poly {n : Type} [DecidableEq n] [Fintype n] (e : TensorExpr) (v w : e.idx n → ℂ)
      (hv : IsRationalPoint ℚ v) (hw : IsRationalPoint qbar w) :
    ∃ p : MvPolynomial (Bool × n × n) qbar, ∀ g : GL n ℂ,
      MvPolynomial.aeval (glEntries g) p = w ⬝ᵥ ((e.eval g).val *ᵥ v)

end OAI.NumberTheory.Transcendence.MixedTate.OneEquations
