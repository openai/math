module

public import Mathlib.Computability.Partrec
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.LocalLoss
public import OAI.NumberTheory.Vojta.Unbounded.FieldTerms
public import OAI.NumberTheory.Vojta.Unbounded.ProjectiveRadical

/-!
# Linear forms bound with effective degree control (interface)

A version of the paper's thm:forms with the following conventions.

* It's enough to handle unimodular frames over ℤ as basis changes, and
  we allow a list of just some bases.
* View a "basis" as an arbitrary tuple indexing entries in a finite tuple
  of form-values. They are not required actually independent or even
  nonrepeating; the change of basis data and pointwise relations are
  the only hypotheses connecting them.
* Rather than the field cost involving generators, already use the simpler
  (larger) one involving the degree and discriminant.
* State for arbitrary local selection function (in particular can
  select the maximizing basis at each place).
* "Effective" here refers just to an upper bound for the degree, and
  is expressed for an integer parameter `E` which scales as 1/ε.
  No control on the height of the equation or on the constant in the
  Diophantine bound.

`α` indexes coordinates in a basis, `β` indexes bases,
`γ` indexes form-values.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.Transcendence.Arith MvPolynomial
open Fintype (card)

/-- Coefficient of projective height in the linear forms bound. -/
def factor (α γ : Type) [Fintype α] [Fintype γ] (E : ℕ) : ℝ :=
  card α + 100 * (card α : ℝ) ^ 2 * card γ / E

/-- Linear forms bound interface. `idx` gives the list of indices of the
entries in each basis. `M` is to take basis coordinates *to* reference
basis coordinates. `deg` is the function giving the degree of the
exceptional polynomial from the number of coordinates in a basis,
number of bases, and parameter `E`. -/
def UniformFormsBound (deg : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (α β : Type)
    [Fintype α] [DecidableEq α] [Nontrivial α]
    [Fintype β] [DecidableEq β] [Nontrivial β],
  let d := deg (card α) (card β)
  Computable d ∧
  ∀ (γ : Type) [Fintype γ] [DecidableEq γ] [Nonempty γ]
    (idx : β → α → γ) (base : β) (M : β → (Matrix α α ℤ)ˣ)
    (E : ℕ), 10 * card α ≤ E →
  ∃ P : MvPolynomial α ℚ, P ≠ 0 ∧ P.IsHomogeneous (d E) ∧
  ∀ u : ℝ, 0 < u → ∃ C : ℝ,
  ∀ (K : Type) [Field K] [NumberField K] (a : γ → K),
    aeval (a ∘ idx base) P ≠ 0 →
    (∀ i, a i ≠ 0) →
    (∀ b, ((M b).val.map (Int.castRingHom K)).mulVec (a ∘ idx b) = a ∘ idx base) →
    ∀ sel : Place K → β,
      Gauge.mean (fun v => ∑ i, lam a v (idx (sel v) i)) ≤
        factor α γ E * projectiveHeight a + radical a + C * cost u K

end OAI.NumberTheory.Vojta.Unbounded.LinearForms
