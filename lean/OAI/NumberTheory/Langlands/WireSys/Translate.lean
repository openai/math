module

public import OAI.NumberTheory.Langlands.WireSys.Sub.Horizontal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Forms
public import OAI.NumberTheory.Langlands.WireSys.Act
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedId

/-!
# Lifting wire symmetries

Totalized definition. Given an endomorphism of a wire system, if it can be
lifted to a based self-map of the model scaling degrees, `liftEnd` chooses
one such self-map. Otherwise, fall back to the identity.

In particular a choice of translation self-map on the resolution of a
horizontal action. Here the lift works provided the action scales degree
and (if working at completed forms) the target has complete forms.
-/

namespace OAI.NumberTheory.Langlands.WireSys

open ArithmeticIntersections Arith

namespace ArithModel

public noncomputable section

variable {C : Ac.{0}} [Tensor C] {S T : WireSys C}

@[expose] def Lifts (M : S.ArithModel) (N : T.ArithModel) (f : S.Emb T)
    (m : BasedTMap M.F N.F) : Prop :=
  ∀ ⦃X⦄ (p : S.pred X), m.cut (M.cut p) = N.cut (f p)

@[expose] def ScaledLift (M : S.ArithModel) (N : T.ArithModel) (f : S.Emb T)
    (m : BasedTMap M.F N.F) : Prop :=
  M.Lifts N f m ∧ ∃ a, 0 < a ∧ m.Affine a 0

open Classical in
def liftEnd (M : S.ArithModel) (f : S.Emb S) : BasedTMap M.F M.F :=
  if h : ∃ m, M.ScaledLift M f m then h.choose else (BasedMap.id M.F).toBasedTMap

theorem liftEnd_spec_of_exists (M : S.ArithModel) (f : S.Emb S)
    (h : ∃ m, M.ScaledLift M f m) :
    M.ScaledLift M f (M.liftEnd f) := by
  rw [liftEnd, dite_eq_left h]
  exact h.choose_spec

end

end ArithModel

namespace SubRightAct

@[expose] public noncomputable section

variable {R : Arith} [R.NeutralTensor] {G : Type*} [Monoid G]

/-- Translation on the horizontal arithmetic. -/
abbrev translate (D : R.wires.SubRightAct G) (close : Bool) (z : G) :
    BasedTMap (D.sub.horiz close).F (D.sub.horiz close).F :=
  (D.sub.horiz close).liftEnd (D.action.act z)

end

end SubRightAct
end OAI.NumberTheory.Langlands.WireSys
