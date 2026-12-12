module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Action
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.BitTests

/-!
# Flag equivariance (*Arithmetic estimates* §E.4a) — law statements
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace StateSpace

class FlagLaw : Prop where
  gradeQ_act [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type}
      [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      {g : Matrix ι ι ℝ} {h : Matrix κ κ ℝ} (hg : g.det ≠ 0) (hh : h.det ≠ 0)
      (b : Matrix κ ι ℝ) (x : StateSpace A t (ι ⊕ κ)) :
    (x.act (Matrix.fromBlocks g 0 b h)).gradeQ = x.gradeQ.act g
  gradeK_act [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type}
      [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      {g : Matrix ι ι ℝ} {h : Matrix κ κ ℝ} (hg : g.det ≠ 0) (hh : h.det ≠ 0)
      (b : Matrix κ ι ℝ) (x : StateSpace A t (ι ⊕ κ)) :
    (x.act (Matrix.fromBlocks g 0 b h)).gradeK = x.gradeK.act h
  cgradeQ_label [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type}
      [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      {g : Matrix ι ι ℂ} {h : Matrix κ κ ℂ} (hg : g.det ≠ 0) (hh : h.det ≠ 0)
      (b : Matrix κ ι ℂ) (x : ComplexState A t (ι ⊕ κ)) :
    (x.label (Matrix.fromBlocks g 0 b h)).cgradeQ = x.cgradeQ.label g
  cgradeK_label [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type}
      [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      {g : Matrix ι ι ℂ} {h : Matrix κ κ ℂ} (hg : g.det ≠ 0) (hh : h.det ≠ 0)
      (b : Matrix κ ι ℂ) (x : ComplexState A t (ι ⊕ κ)) :
    (x.label (Matrix.fromBlocks g 0 b h)).cgradeK = x.cgradeK.label h
  cgradeQ_wire [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type}
      [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      {g : Matrix ι ι ℂ} {h : Matrix κ κ ℂ} (hg : g.det ≠ 0) (hh : h.det ≠ 0)
      (b : Matrix ι κ ℂ) (x : ComplexState A t (ι ⊕ κ)) :
    (x.wire (Matrix.fromBlocks g b 0 h)).cgradeQ = x.cgradeQ.wire g
  cgradeK_wire [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type}
      [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      {g : Matrix ι ι ℂ} {h : Matrix κ κ ℂ} (hg : g.det ≠ 0) (hh : h.det ≠ 0)
      (b : Matrix ι κ ℂ) (x : ComplexState A t (ι ⊕ κ)) :
    (x.wire (Matrix.fromBlocks g b 0 h)).cgradeK = x.cgradeK.wire h

export FlagLaw (gradeQ_act gradeK_act cgradeQ_label cgradeK_label cgradeQ_wire cgradeK_wire)

class FlagFacts : Prop where
  flagLaw : FlagLaw

attribute [instance] FlagFacts.flagLaw

end StateSpace
end OAI.NumberTheory.Transcendence.PeriodBounds
