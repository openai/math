module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ActiveAPI
public import OAI.NumberTheory.Langlands.WireSys.ArithModel.RegularFix
import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.MoveLevel

/-!
# Restricting to a stage
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {J : Type} [Finite J] {y : J}

variable (e : T.Active y) (L : T.Level)

abbrev frame (J : Type) [Finite J] (L : T.Level) := T.stages (fun _ : J => L)

abbrev model := e.model.restrict (frame J L)

variable [ActiveAPI] [B.Valid] [T.Valid] [e.Valid]

theorem regular : (model e L).Regular := by
  refine e.regular.pre_of_fix (frame J L).incl (T.action J)
    {u | ∀ i, TimeGroup.map L.proj (u i) = 1} ?_ ?_
  · intro u hu X p
    change (e.F.bundle X).d (e.cut (T.act u p)) = (e.F.bundle X).d (e.cut p)
    have g : scale (u y) = 1 :=
      calc
        _ = scale (TimeGroup.map L.proj (u y)) := rfl
        _ = _ := by rw [hu y,scale_one]
    rw [e.d_cut,e.d_cut,T.d_act,g,EReal.coe_one,one_mul]
  · intro X p
    change (∀ u, (∀ i, TimeGroup.map L.proj (u i) = 1) → T.act u p = p) ↔ _
    rw [← fix_stage]
    refine ⟨fun hp => ⟨⟨p,hp⟩,rfl⟩, ?_⟩
    rintro ⟨q,rfl⟩
    exact q.2

end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
