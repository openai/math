module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Flag
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.FlagsLevel
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.MotionComplex
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Coordinate flag lemma
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace Level

open Matrix

variable [Arena.Facts] [AmbientSpace.AmbientFacts] [CoreFacts] [TensorFacts]
    [GradeFacts] [CodeFacts] [ActionFacts]
variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {g : Matrix ι ι ℂ} {h : Matrix κ κ ℂ}

lemma both_label (hg : g.det ≠ 0) (hh : h.det ≠ 0)
    (b : Matrix κ ι ℂ) (x : ComplexState A t (ι ⊕ κ)) :
    (x.label (fromBlocks g 0 b h)).cgradeQ = x.cgradeQ.label g ∧
    (x.label (fromBlocks g 0 b h)).cgradeK = x.cgradeK.label h := by
  have dr := realify_det_ne (show (fromBlocks g 0 b h).det ≠ 0 by simp [hg,hh])
  unfold cgradeQ cgradeK label
  rw [← act_reindex dr, realify_fromBlocks, realify_zero,
    ← Matrix.reindex_symm, Equiv.apply_symm_apply]
  exact both (realify_det_ne hg) (realify_det_ne hh) ..

variable [ComplexFacts]

lemma both_wire (hg : g.det ≠ 0) (hh : h.det ≠ 0)
    (b : Matrix ι κ ℂ) (x : ComplexState A t (ι ⊕ κ)) :
    (x.wire (fromBlocks g b 0 h)).cgradeQ = x.cgradeQ.wire g ∧
    (x.wire (fromBlocks g b 0 h)).cgradeK = x.cgradeK.wire h := by
  have u := (isUnit_iff_isUnit_det _).mpr hg.isUnit
  have v := (isUnit_iff_isUnit_det _).mpr hh.isUnit
  simp only [wire_eq_label, inv_fromBlocks_zero₂₁_of_isUnit_iff _ _ _ (iff_of_true u v),
    fromBlocks_transpose, transpose_zero]
  exact both_label (WireAux.det_ne hg) (WireAux.det_ne hh) ..

end Level

theorem FlagLaw.of_prerequisites
    [Arena.Facts] [AmbientSpace.AmbientFacts] [CoreFacts] [TensorFacts]
    [GradeFacts] [CodeFacts] [ActionFacts] [ComplexFacts] : FlagLaw where
  gradeQ_act a b c x := (Level.both a b c x).1
  gradeK_act a b c x := (Level.both a b c x).2
  cgradeQ_label a b c x := (Level.both_label a b c x).1
  cgradeK_label a b c x := (Level.both_label a b c x).2
  cgradeQ_wire a b c x := (Level.both_wire a b c x).1
  cgradeK_wire a b c x := (Level.both_wire a b c x).2

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
