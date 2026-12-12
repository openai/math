module

public import Mathlib.Order.Filter.FilterProduct
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Defs
public import OAI.NumberTheory.Vojta.Geometry.LogDifferential.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Boundary
open OAI.NumberTheory.Transcendence.Arith
open Filter

/-- Charge for a chart at a finite place on ℚ: log p once if some chosen coordinate
is not a unit. No charge at ∞. -/
def charge {I : Type} (v : Place ℚ) (y : I → ℚ) : ℝ := by
  classical
  exact match v with
  | .inf _ => 0
  | .fin v => if ∀ i, v.abv (y i) = 1 then 0 else Real.log (v.resPrime.val : ℝ)

/-!
Consider a purely transcendental field E with representatives of its elements
in a rational ultraproduct; think of these as evaluations at a sequence of
generic points. Assume bounded height relative to some scale H tending to infinity.
Given a basis of the Kähler module, finitely many systems of rational coordinates
y with nonvanishing dlog Jacobian j relative to that basis.
Choose any system ("chart") at each rational place separately.
Bound the sum of log sizes of the evaluated j in the chosen charts,
minus the truncated charges, by o(H) in the ultralimit.
Choice of basis harmless by product formula.
-/


def RationalLogJacobianBound : Prop :=
  ∀ (S : Type) (u : Ultrafilter S) (H : S → ℝ), Tendsto H (u : Filter S) atTop →
  ∀ (E : Type) [Field E] [Algebra ℚ E]
    (φ : E →+* Germ (u : Filter S) ℚ) (ev : E → S → ℚ),
    (∀ a, φ a = (ev a : Germ (u : Filter S) ℚ)) →
    (∀ a, ∃ C : ℝ, ∀ᶠ s in (u : Filter S), height (ev a s) ≤ C * H s) →
  ∀ (I : Type) [Fintype I] [DecidableEq I] (x : I → E),
    AlgebraicIndependent ℚ x →
    IntermediateField.adjoin ℚ (Set.range x) = ⊤ →
  ∀ (b : Module.Basis I E Ω[E⁄ℚ]) (A : Type) [Fintype A] [Nonempty A]
    (y : A → I → E) (j : A → E),
    (∀ a, j a = b.det (fun i => dlog ℚ (y a i))) →
    (∀ a, j a ≠ 0) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s in (u : Filter S), ∀ c : Place ℚ → A,
      ∑ᶠ v : Place ℚ, (Real.log (v.abv (ev (j (c v)) s)) -
        charge v (fun i => ev (y (c v) i) s)) ≤ ε * H s

end OAI.NumberTheory.Vojta.Geometry.Boundary
