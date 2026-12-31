module

public import OAI.NumberTheory.Langlands.RankUL
public import OAI.NumberTheory.Langlands.PPLengthBasic

/-!
# Rank ultraproduct of pullbacks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.RankUL

open scoped Ac

universe u
variable {C D : Ac.{u}} {I : Type*} {U : UFrame I} {S : I → RawPP C}
variable {L : ∀ i, (S i).Length ℝ} {T : RankPP C}
variable (Q : RankUL U L T) (F : AF D C)

/-- Pullback of the rank ultraproduct is a rank ultraproduct. -/
def pull : RankUL U (fun i => (L i).pull F) (T.pull F) where
  cls := Q.cls
  surj := Q.surj
  tendsto_len := Q.tendsto_len
  cls_top := Q.cls_top
  cls_bot := Q.cls_bot
  cls_sup := Q.cls_sup
  cls_inf := Q.cls_inf
  cls_map f := Q.cls_map (F.map f)
  cls_pre f := Q.cls_pre (F.map f)

theorem pull_cls {X} (p : ∀ i, ((S i).pull F).pred X) :
    (Q.pull F).cls p = Q.cls p := rfl

end OAI.NumberTheory.Langlands.RankUL
