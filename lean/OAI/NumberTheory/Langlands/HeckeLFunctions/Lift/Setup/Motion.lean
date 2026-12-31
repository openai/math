module

public import OAI.NumberTheory.Langlands.LiftAction
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Family.Descends.DecDown
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Compare

/-! Deck actions on lift extensions. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift

open CategoryTheory FundamentalCurve Sites Forms

variable {k : Type} [Field k] {D : Display k} {P : Type} [AddCommGroup P]
  [Module ℝ P] [Lattice P] {G : Type} [Group G]
  (U : Setup D P) (S : Deck D G)

/-- Deck action on a setup. -/
structure Setup.Motion where
  p : G → P →ₗ[ℝ] P
  p_one (x) : p 1 x = x
  p_mul (g h x) : p (g * h) x = p h (p g x)
  compare (g) : U.Compare U (S.move g) (p g)

namespace Setup.Motion
variable {U S} (m : U.Motion S)

include m

lemma descends : U.family.Descends S := fun g => (m.compare g).mapping

variable (T : VP (Deco.display k))

/-- Descent data on a decorated system. -/
abbrev down : S.Down (decPull T U.family) := m.descends.down T

lemma move_eq (g X) :
    (m.down T).move g X = (decMor T (m.compare g).mapping).app X :=
  m.descends.move T g X

lemma vmor_eq (g) :
    (m.down T).vmor g = decMor T (m.compare g).mapping :=
  VMor.ext (funext (m.move_eq T g))

variable [Points k] [HaveOmega k] [IsSite D] [U.Good]

/-- Action on lift extension. -/
def action : U.ext.Action S where
  t := m.down _
  d := m.down _
  p := m.p
  p_one := m.p_one
  p_mul := m.p_mul
  lifted_move g X _ _ _ h := by
    rw [move_eq, move_eq]
    exact (m.compare g).cmp.lifted h
  lifts_move g X _ _ h := by
    rw [move_eq]
    exact (m.compare g).cmp.lifts h

lemma action_p : m.action.p = m.p := rfl

lemma action_comparison (g) :
    m.action.comparison g = (m.compare g).cmp :=
  Extension.Comparison.ext (m.vmor_eq _ g) (m.vmor_eq _ g) rfl

end Setup.Motion
end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift
