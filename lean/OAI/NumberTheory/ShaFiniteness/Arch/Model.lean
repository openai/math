module

public import OAI.NumberTheory.ShaFiniteness.Ops.States
public import OAI.NumberTheory.ShaFiniteness.FS.Fine
public import OAI.NumberTheory.ShaFiniteness.Arch.Recipe

/-!
# Calibration and recipes in a model
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR Stage.Obj

variable {D : Script} [TapeTheory] [FlagTheory.{1}]

lemma Model.calibrated (S : Model D) (h : S.meter.Tensor) :
    S.tape.Calibrated S.raw where
  action := S.action_raw
  tensor := S.tensor_raw h
  cheap a r := by
    rw [S.dial_raw, S.cut_rawFlag]
    exact S.cheap_dial a r
  inv a r := by
    rw [S.dial_raw, S.cut_rawFlag]
    exact S.inv _

lemma Tape.Recipe.fine {S : Model D} {I} {X}
    (h : S.tape.Recipe S.raw I X) : S.Fine X := by
  induction h with
  | bot => exact S.fine_bot
  | top => exact S.fine_top
  | ray hz r =>
    rw [S.eval_raw, S.cut_rawFlag]
    exact ⟨S.good _, (S.cheap_eval _ r).1⟩
  | proj hf _ _ =>
    rw [← Hom.map_top]
    exact S.fine_top.map hf.rat
  | map hf _ ih => exact ih.map hf.rat
  | inf _ _ h₁ h₂ => exact h₁.inf h₂
  | sup _ _ h₁ h₂ => exact h₁.sup h₂

end OAI.NumberTheory.ShaFiniteness
