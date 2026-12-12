module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Action
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.BitTests

/-!
# Coordinate grading — law statements
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace StateSpace

def swapRight (ι κ : Type) : Equiv.Perm (Bool × (ι ⊕ κ)) :=
  let e := Equiv.prodSumDistrib Bool ι κ
  e.trans <| (Equiv.sumCongr (.refl _) (Equiv.prodCongr (Equiv.swap false true) (.refl κ))).trans e.symm

class GradeLaw : Prop where
  sq_grade [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      (x y : StateSpace A t (ι ⊕ κ)) :
    dist x.gradeQ y.gradeQ ^ 2 + dist x.gradeK y.gradeK ^ 2 ≤ dist x y ^ 2
  length_grade [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      {x : StateSpace A t (ι ⊕ κ)} (h : x.Localized) :
    x.gradeQ.length + x.gradeK.length = x.length
  split_swap [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      {x : StateSpace A t (ι ⊕ κ)}
      (h : (x.power Bool).reindex (swapRight ι κ) = x.power Bool) :
    x = x.gradeQ.tensor x.gradeK
  close_gradeQ [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      {a : Bond} {S : ℝ} {x : StateSpace A t (ι ⊕ κ)} (h : x.Close a S) :
    x.gradeQ.Close a S
  localized_gradeQ [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      {x : StateSpace A t (ι ⊕ κ)} (h : x.Localized) :
    x.gradeQ.Localized
  gradeQ_tensor [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      (x : StateSpace A t ι) (y : StateSpace A t κ) :
    (x.tensor y).gradeQ = x
  close_gradeK [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      {a : Bond} {S : ℝ} {x : StateSpace A t (ι ⊕ κ)} (h : x.Close a S) :
    x.gradeK.Close a S
  localized_gradeK [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      {x : StateSpace A t (ι ⊕ κ)} (h : x.Localized) :
    x.gradeK.Localized
  gradeK_tensor [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      (x : StateSpace A t ι) (y : StateSpace A t κ) :
    (x.tensor y).gradeK = y
  gradeQ_pile [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      {ν : Type} [Finite ν] (x : ν → StateSpace A t (ι ⊕ κ)) :
    ((pile x).reindex (Equiv.prodSumDistrib ..)).gradeQ = pile fun i => (x i).gradeQ
  gradeK_pile [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      {ν : Type} [Finite ν] (x : ν → StateSpace A t (ι ⊕ κ)) :
    ((pile x).reindex (Equiv.prodSumDistrib ..)).gradeK = pile fun i => (x i).gradeK
  val_gradeQ [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      (x : StateSpace A t (ι ⊕ κ)) : x.gradeQ.val = x.val.gradeQ
  val_gradeK [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      (x : StateSpace A t (ι ⊕ κ)) : x.gradeK.val = x.val.gradeK

class CGradeLaw : Prop where
  sq_cgrade [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      (x y : ComplexState A t (ι ⊕ κ)) :
    dist x.cgradeQ y.cgradeQ ^ 2 + dist x.cgradeK y.cgradeK ^ 2 ≤ dist x y ^ 2
  length_cgrade [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      {x : ComplexState A t (ι ⊕ κ)} (h : x.Localized) :
    x.cgradeQ.length + x.cgradeK.length = x.length
  csplit_swap [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      {x : ComplexState A t (ι ⊕ κ)}
      (h : (x.cpower Bool).creindex (swapRight ι κ) = x.cpower Bool) :
    x = x.cgradeQ.ctensor x.cgradeK
  close_cgradeQ [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      {a : Bond} {S : ℝ} {x : ComplexState A t (ι ⊕ κ)} (h : x.Close a S) :
    x.cgradeQ.Close a S
  localized_cgradeQ [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      {x : ComplexState A t (ι ⊕ κ)} (h : x.Localized) :
    x.cgradeQ.Localized
  cgradeQ_ctensor [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      (x : ComplexState A t ι) (y : ComplexState A t κ) :
    (x.ctensor y).cgradeQ = x
  close_cgradeK [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      {a : Bond} {S : ℝ} {x : ComplexState A t (ι ⊕ κ)} (h : x.Close a S) :
    x.cgradeK.Close a S
  localized_cgradeK [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      {x : ComplexState A t (ι ⊕ κ)} (h : x.Localized) :
    x.cgradeK.Localized
  cgradeK_ctensor [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      (x : ComplexState A t ι) (y : ComplexState A t κ) :
    (x.ctensor y).cgradeK = y
  cgradeQ_cpile [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      {ν : Type} [Finite ν] (x : ν → ComplexState A t (ι ⊕ κ)) :
    ((cpile x).creindex (Equiv.prodSumDistrib ..)).cgradeQ = cpile fun i => (x i).cgradeQ
  cgradeK_cpile [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]
      {ν : Type} [Finite ν] (x : ν → ComplexState A t (ι ⊕ κ)) :
    ((cpile x).creindex (Equiv.prodSumDistrib ..)).cgradeK = cpile fun i => (x i).cgradeK

export GradeLaw (sq_grade length_grade split_swap close_gradeQ localized_gradeQ gradeQ_tensor
  close_gradeK localized_gradeK gradeK_tensor gradeQ_pile gradeK_pile val_gradeQ val_gradeK)
export CGradeLaw (sq_cgrade length_cgrade csplit_swap close_cgradeQ localized_cgradeQ
  cgradeQ_ctensor close_cgradeK localized_cgradeK cgradeK_ctensor cgradeQ_cpile cgradeK_cpile)

class GradeFacts : Prop where
  gradeLaw : GradeLaw
  cGradeLaw : CGradeLaw

attribute [instance] GradeFacts.gradeLaw GradeFacts.cGradeLaw

end StateSpace
end OAI.NumberTheory.Transcendence.PeriodBounds
