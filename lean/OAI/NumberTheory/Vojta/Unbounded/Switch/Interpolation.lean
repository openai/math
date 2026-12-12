module

public import OAI.NumberTheory.Vojta.Unbounded.Switch.GeneratedExpressions
public import OAI.NumberTheory.Vojta.Unbounded.Switch.ProjectiveLineSpecialization

/-! The interpolation-family condition for a single move, to be used
for switching as in Main lines 3370–3483.

For each of the two choices `a`, we ask for a tuple and a scalar depending
on `t`. They stand for $y=g_t(x)$ and $\Delta$. They have the prescribed
specializations at 0, 1 and infinity. At "new places", an extra generated
chart needs to overpay the pulling-back cost. For this condition we may work
purely valuatively; it suffices to produce a chart with a valuation-strict
inequality for one valuation at a time (see analytic transfer).
-/

@[expose] public section

namespace OAI.NumberTheory.Vojta.Unbounded.Switch

open Filter

variable {I K : Type} [Field K] [CharZero K]

/-- Condition covering new places. `y` is the full target tuple (including the
parameter). A valuation merits attention when some entry acquires a pole,
or $\Delta$ is not a unit. `t` is assumed integral along with `x`. -/
def Pays (x : I → K) (t : K) (y : Option I → K) (Δ : K) (helpers : Set K) : Prop :=
  ∀ O : ValuationSubring K, (∀ q, algebraMap ℚ K q ∈ O) →
  (∀ i, x i ∈ O) → t ∈ O →
  (O.valuation Δ ≠ 1 ∨ ∃ i, y i ∉ O) →
  ∃ j ∈ helpers, 1 < O.valuation (Δ * j)

/-- Requested specializations. -/
def Endpoints (a : Bool) (f : K → K) (x y : K) : Prop :=
  Specializes (some 0) f x ∧ Specializes (some 1) f y ∧
    Specializes none f (if a then y else x)

variable [DecidableEq I] [Fintype I]

/-- All expressions generated strictly below the current level. -/
def helpers (n : ℕ) (y : I → K) : Set K :=
  {j | ∃ l, Generated y j l ∧ ∀ m ∈ l, m < n}

/-- Interpolating families for a move of level `n`, from tuple `x` to tuple
`z` with factor `d`. Generic here means cocountable. When checking payment
we allow the target tuple including the parameter to be assumed algebraically
independent; this is possible thanks to the specialization at zero. -/
def Interpolation (x z : I → K) (d : K) (n : ℕ) : Prop :=
  ∀ a : Bool, ∃ (y : K → I → K) (Δ : K → K),
    (∀ i, Endpoints a (fun t => y t i) (x i) (z i)) ∧
    Endpoints a Δ 1 d ∧
    ∀ᶠ t in cocountable, AlgebraicIndependent ℚ (extend x t) →
      AlgebraicIndependent ℚ (extend (y t) t) → Δ t ≠ 0 →
      Pays x t (extend (y t) t) (Δ t) (helpers n (extend (y t) t))

end OAI.NumberTheory.Vojta.Unbounded.Switch
