module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Lift
public import OAI.NumberTheory.Transcendence.MixedTate.TMatrix.Velocity
public import OAI.NumberTheory.Transcendence.Groups.RSys.Block
public import OAI.NumberTheory.Transcendence.Curves.PeriodDefs

/-! # Modular packet consequences -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular

open Groups

/-- Background field of short and Tate-shaped periods.
Used to strengthen the algebraic independence and translation inputs. -/
def baseField : IntermediateField qbar ℂ :=
  shortField MumfordTate.HGeometric ⊔ tateShapedField MumfordTate.HGeometric

/-- Additional conclusions for all choices of good packets. -/
class Consequences : Prop where
  curve {O : Orbit} {m : ℕ} {p : Packet O m} :
    p.Good → matrixField qbar p.E.P ≤ Curves.periodField
  independent {c : Choice} :
    c.Good → AlgebraicIndependent baseField c.coords
  translation {c : Choice} (h : c.Good) {J : Type} [Fintype J] [DecidableEq J]
      {i : J → c.S} (hi : Function.Injective i)
      {n : Type} [DecidableEq n] [Fintype n] {X : HSys n}
      (hX : matrixField qbar X.P ≤ baseField)
      {Y : HSys (Σ j, (i j).val.1.ExtAx)}
      (hY : Y.P = glBlock (fun j => (c.pkt (i j)).E.P))
      (x : ∀ j, (i j).val.1.Ax → ℂ) :
    glSum (1, glBlock (fun j => glTranslation (x j))) ∈
      (X.sum Y).group

end OAI.NumberTheory.Transcendence.MixedTate.Modular
