module

public import OAI.NumberTheory.Transcendence.MumfordTate.K.InterpretationDefs
public import OAI.NumberTheory.Transcendence.Groups.Group.Relations
public import Mathlib.GroupTheory.Nilpotent


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open MvPolynomial

variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable {n : Type} [DecidableEq n] [Fintype n]

/-- Lower central series of the unipotent radical.
`gamma c` for γ_{c+1}, in particular `gamma 0` = U.
Uses ordinary commutator subgroups; they are already closed here. -/
def gamma (X : RSys K I n) (c : ℕ) : Subgroup X.group :=
  X.radical.lowerCentralSeries c

/-- Level c of a tensor subcategory. -/
def Pred.level (p : Pred K I) (c : ℕ) : Pred K I :=
  fun _ _ _ X => p X ∧ X.gamma c = ⊥

/-- `z` is represented on the comparison torsor by a fraction `f/d`
of polynomials in matrix and inverse entries. -/
def IsFraction (X : RSys K I n)
    (z : ℂ) (f d : MvPolynomial (Bool × n × n) K) : Prop :=
  aeval (glEntries X.P) d ≠ 0 ∧
    aeval (glEntries X.P) f / aeval (glEntries X.P) d = z

/-- Invariance of a rational function by a subgroup N. Expressed by
vanishing of the cross difference, on geometric points; i.e. equality
as rational functions (used with denominator nonzero, for generic
comparison over algebraically closed K, so the torsor is irreducible). -/
def InvariantFraction (X : RSys K I n)
    (N : Subgroup X.group) (f d : MvPolynomial (Bool × n × n) K) : Prop :=
  ∀ x ∈ X.torsor, ∀ g ∈ N,
    aeval (glEntries (x * g.val)) f * aeval (glEntries x) d =
    aeval (glEntries x) f * aeval (glEntries (x * g.val)) d

namespace Pred

/-- Variables adjoining to period ring and field for q, freely,
giving the period ring and field for p. -/
structure Variables (q p : Pred K I) (s : Set ℂ) : Prop where
  algebraicIndependent : AlgebraicIndependent q.periodField ((↑) : s → ℂ)
  ring : p.periodRing = q.periodRing ⊔ Algebra.adjoin K s
  field : p.periodField = q.periodField ⊔ IntermediateField.adjoin K s

/-- `thm:K`: relative and absolute polynomiality.

The `relative` statement uses the sup of subalgebras, i.e., the product
inside ℂ. The linear disjointness means this product is isomorphic to the
tensor product over the common base, via multiplication.
-/
structure Polynomiality (p : Pred K I) (h : HT → I) : Prop where
  relative {q d : Pred K I} : q.TensorClosed → d.TensorClosed → q ≤ d → d ≤ p →
    Subalgebra.LinearDisjointOver (q.purePart h).periodRing q.periodRing
      (d.purePart h).periodRing ∧
      ∃ s : Set ℂ,
        let A := q.periodRing ⊔ (d.purePart h).periodRing
        AlgebraicIndependent A ((↑) : s → ℂ) ∧ d.periodRing = A ⊔ Algebra.adjoin K s
  absolute : ∃ s, Variables (p.purePart h) p s

/-- `cor:K-levels`, characterization of levels on one system. -/
structure DetectsLevels (p : Pred K I) (X : RSys K I n) : Prop where
  gamma_closed (c : ℕ) : ZClosed (SetLike.coe (X.gamma c))
  fractions (z : ℂ) : z ∈ matrixField K X.P ↔ ∃ f d, X.IsFraction z f d
  algebraic (c : ℕ) (z : ℂ) (hz : z ∈ matrixField K X.P) :
    IsAlgebraic (p.level c).periodField z ↔ z ∈ (p.level c).periodField
  invariant (c : ℕ) {z f d} (hz : X.IsFraction z f d) :
    X.InvariantFraction (X.gamma c) f d ↔ z ∈ (p.level c).periodField
  regular (c : ℕ) {z : ℂ} (hz : z ∈ matrixAlg K X.P) :
    z ∈ (p.level c).periodRing ↔ z ∈ (p.level c).periodField

/-- Filtration properties and `cor:K-levels`. The variable sets are
cumulative (the successive sets are the differences). -/
structure Levels (p : Pred K I) (h : HT → I) : Prop where
  tensor_closed (c : ℕ) : (p.level c).TensorClosed
  pure_part : p.level 0 = p.purePart h
  monotone : Monotone p.level
  exhaustive : (⨆ c, p.level c) = p
  exists_variables : ∃ s : ℕ → Set ℂ, Monotone s ∧ s 0 = ∅ ∧
    Variables (p.purePart h) p (⋃ c, s c) ∧
    ∀ c, Variables (p.purePart h) (p.level c) (s c)
  detects ⦃n : Type⦄ [DecidableEq n] [Fintype n] ⦃X : RSys K I n⦄ :
    p X → DetectsLevels p X

/-- K structure statements and interpretation corroboration. -/
structure KStructure (p : Pred qbar HT) : Prop where
  interpretation : p.HInterpretation
  intersection : p.HasIntersection
  grade : p.GradeResults id
  polynomiality : p.Polynomiality id
  levels : p.Levels id

end Pred

/-- Assembly node for the abstract theory. -/
class KStructureTheory : Prop where
  results {p : Pred qbar HT} : p.HCategory → p.KStructure

end OAI.NumberTheory.Transcendence.Groups.RSys
