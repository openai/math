module

public import OAI.NumberTheory.Vojta.Unbounded.Switch.AsymptoticBounds
public import OAI.NumberTheory.Vojta.Unbounded.Switch.Interpolation

/-!
# Local interpolation principle: analytic part

This is a version of Main Lemma "Local interpolation" (`lem:switch`).
We work in the stage field (generic sequences of moderate height),
where the formal logarithmic Jacobians are just field elements. A family
need only interpolate the Jacobians in the precise sense stated below;
how they arise plays no role in this analytic argument.

At a switch, a violation of (JT) for a source list would transfer to a
violation for an interpolated target list, supplemented by finitely many
lower-level Jacobians chosen to compensate for new places where integrality
or determinant-unit conditions fail.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Switch

open Filter

namespace Stage

variable {I : Type} {s : Stage} {J : Finset s.K}

/-- Given states `σ` at the source list, the functions `g j`
interpolate at the states and repeat state `a` at infinity. -/
def AtStates (σ : J → Bool) (a : Bool) (g : J → s.K → s.K) : Prop :=
  (∀ j, Specializes (some (state (σ j))) (g j) j) ∧
  (∀ j, σ j = a → Specializes none (g j) j)

/-- At this parameter, the pullbacks (`d` times target Jacobians) include
`g j t / (t − state)`; this corresponds to extending each chart by the
last slot `t − state`. We ask (JT) at the extended tuple `(y,t)` on the
resulting target list enlarged by any finite selection from `Z`. -/
def SwitchTo (x : I → s.K) (σ : J → Bool) (g : J → s.K → s.K) (t : s.K) : Prop :=
  ∃ (y : I → s.K) (d : s.K) (Z : Set s.K), d ≠ 0 ∧ Pays x t (extend y t) d Z ∧
    ∀ L : Finset s.K, ↑L ⊆ Z → ∃ T : Finset s.K,
      L ⊆ T ∧ (∀ j, ∃ z ∈ T, d * z = g j t / (t - state (σ j))) ∧
      Good (extend y t) T

/-- Switch principle. -/
def CanSwitch (s : Stage) : Prop :=
  ∀ {I : Type} [Fintype I] {x : I → s.K} {J : Finset s.K}, (∀ j ∈ J, j ≠ 0) →
    ∀ σ : J → Bool,
      (∀ a, ∃ g, AtStates σ a g ∧ ∀ᶠ t in cocountable, SwitchTo x σ g t) →
      Good x J

end Stage
end OAI.NumberTheory.Vojta.Unbounded.Switch
