module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Paint
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.ScoreTensorGrid

/-!
# Rules for preserving latch invariance under transformations
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Palette.Latched

open GaloisReciprocity

variable {S : Static} {G I : Type} {P : Palette S G I} {X : Screen S}
  {F H : X.Flag P.core} {s t : ℝ}

theorem invariant (hf : P.Latched X F t) :
    X.run P.latch.port (X.adjoin F (P.cold.scale t)) =
      X.adjoin F (P.cold.scale t) := hf

theorem play (X : Screen S) {f : S.Flag P.core} (hf : P.Latched S.screen f t) :
    P.Latched X (X.play f) t := by
  simp only [Latched, ← X.play_adjoin, ← X.play_run]
  exact congrArg _ hf

theorem scale (hf : P.Latched X F t) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    P.Latched X (F.scale s) (s * t) := by
  have e : P.cold.scale (s * t) = (P.cold.scale t).scale s := by
    apply Score2.toScore_injective; exact (Score.scale_scale _ ht hs).symm
  simp only [Latched, e, X.adjoin_scale, Rack.run_scale, hf.invariant]

theorem sup (hf : P.Latched X F t) (hh : P.Latched X H t) :
    P.Latched X (F ⊔ H) t := by
  have e (D : S.Flag P.core) :
      X.adjoin (F ⊔ H) D = X.adjoin F D ⊔ X.adjoin H D := by
    apply Score2.toScore_injective
    exact (X.registers (Port.apart P.core P.core)).tensor_sup_left F D H
  simp only [Latched, e, Rack.run_sup, hf.invariant, hh.invariant]

theorem inf (hf : P.Latched X F t) (hh : P.Latched X H t) :
    P.Latched X (F ⊓ H) t := by
  have e (D : S.Flag P.core) :
      X.adjoin (F ⊓ H) D = X.adjoin F D ⊓ X.adjoin H D := by
    apply Score2.toScore_injective
    exact (X.registers (Port.apart P.core P.core)).tensor_inf_left F D H
  simp only [Latched, e, Rack.run_inf, hf.invariant, hh.invariant]

theorem addConst (hf : P.Latched X F t) (a : ℝ) :
    P.Latched X (F.addConst a) t := by
  have e : F.addConst a = F + Score2.constant a := by
    apply Score2.toScore_injective; exact Score.addConst_eq_add ..
  simp only [Latched, e]
  rw [X.adjoin_add_left, Rack.run_add, hf.invariant,
    Rack.run_constant, Rack.run_constant]

theorem constant (h : P.Latched X 0 t) (a : ℝ) :
    P.Latched X (Score2.constant a) t := by
  have e : (0 : X.Flag P.core).addConst a = Score2.constant a := by
    apply Score2.toScore_injective
    simp [Score.addConst_eq_add]
  exact e ▸ h.addConst a

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Palette.Latched
