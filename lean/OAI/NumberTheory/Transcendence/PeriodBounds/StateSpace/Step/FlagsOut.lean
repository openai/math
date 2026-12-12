module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Comparator
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.FlagsMeshGluing
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.FlagsRotor
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.TensorMany

/-!
# Tensor and symmetry of comparator
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace Rotor

open Matrix
open Equiv (sumSumSumComm)

section
variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]

lemma diff_zip :
    diffMat (ι ⊕ κ) ℝ = Matrix.reindex (sumSumSumComm ..) (sumSumSumComm ..)
      (fromBlocks (diffMat ι ℝ) 0 0 (diffMat κ ℝ)) := by
  ext ((_|_)|(_|_)) ((_|_)|(_|_)) <;> simp [diffMat, one_apply]

lemma diff_rel (e : ι ≃ κ) :
    diffMat κ ℝ = Matrix.reindex (e.sumCongr e) (e.sumCongr e) (diffMat ι ℝ) := by
  ext (_|_) (_|_) <;> simp [diffMat, one_apply]

variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} [Fintype ι] [Fintype κ]
variable [ActionFacts]

lemma whirl_act {g : Matrix ι ι ℝ} (hg : g.det ≠ 0) (x y : StateSpace A t ι) :
    whirl (x.act g) (y.act g) = (whirl x y).act (fromBlocks g 0 0 g) := by
  have h : (fromBlocks g 0 0 g).det ≠ 0 := by simp [hg]
  rw [whirl, whirl, ← act_tensor hg hg, ← act_mul det_ne h, ← act_mul h det_ne]
  simp [diffMat, fromBlocks_multiply]

variable [TensorFacts]

lemma whirl_tensor (x y : StateSpace A t ι) (x' y' : StateSpace A t κ) :
    whirl (x.tensor x') (y.tensor y') =
      ((whirl x y).tensor (whirl x' y')).reindex (sumSumSumComm ..) := by
  rw [whirl, whirl, whirl, diff_zip, ← Mirror.zip_tensor, act_reindex, act_tensor det_ne det_ne]
  simp [det_ne]

lemma whirl_rel (e : ι ≃ κ) (x y : StateSpace A t ι) :
    whirl (x.reindex e) (y.reindex e) = (whirl x y).reindex (e.sumCongr e) := by
  rw [whirl, whirl, diff_rel e, ← reindex_tensor, act_reindex det_ne]

end

variable [Arena.Facts] [AmbientSpace.AmbientFacts] [CoreFacts] [TensorFacts]
    [AmbientSpace.GradeBaseFacts] [GradeFacts] [CodeFacts] [ActionFacts]
variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}

lemma lowOut_act [Fintype ι] [DecidableEq ι]
      {g : Matrix ι ι ℝ} (hg : g.det ≠ 0) (x y : StateSpace A t ι) :
    (x.act g).lowOut (y.act g) = (x.lowOut y).act g := by
  rw [whirl_low, whirl_low, whirl_act hg]
  exact (MeshGluing.grades hg hg _).1

lemma lowOut_tensor [Finite ι]
      {κ : Type} [Finite κ] (x y : StateSpace A t ι) (x' y' : StateSpace A t κ) :
    (x.tensor x').lowOut (y.tensor y') = (x.lowOut y).tensor (x'.lowOut y') := by
  classical
  cases nonempty_fintype ι; cases nonempty_fintype κ
  rw [whirl_low, whirl_low, whirl_low, whirl_tensor, MeshGluing.gradeQ_zip]

lemma lowOut_reindex [Finite ι]
      {κ : Type} [Finite κ] (e : ι ≃ κ) (x y : StateSpace A t ι) :
    (x.reindex e).lowOut (y.reindex e) = (x.lowOut y).reindex e := by
  classical
  cases nonempty_fintype ι; cases nonempty_fintype κ
  rw [whirl_low, whirl_low, whirl_rel, gradeQ_reindex]

lemma lowOut_pile [Finite ι]
      {κ : Type} [Finite κ] (x y : κ → StateSpace A t ι) :
    (pile x).lowOut (pile y) = pile (fun i => (x i).lowOut (y i)) := by
  revert κ
  apply @nary_induction_fin
  · intros; exact thin.allEq ..
  intro κ _ _ i ih x y
  rw [Many.pile_peel i x, Many.pile_peel i y, Many.pile_peel i (fun j => (x j).lowOut (y j)),
    lowOut_reindex, lowOut_tensor, ih]

lemma highOut_act [Fintype ι] [DecidableEq ι]
      {g : Matrix ι ι ℝ} (hg : g.det ≠ 0) (x y : StateSpace A t ι) :
    (x.act g).highOut (y.act g) = (x.highOut y).act g := by
  rw [whirl_high, whirl_high, whirl_act hg]
  exact (MeshGluing.grades hg hg _).2

lemma highOut_tensor [Finite ι]
      {κ : Type} [Finite κ] (x y : StateSpace A t ι) (x' y' : StateSpace A t κ) :
    (x.tensor x').highOut (y.tensor y') = (x.highOut y).tensor (x'.highOut y') := by
  classical
  cases nonempty_fintype ι; cases nonempty_fintype κ
  rw [whirl_high, whirl_high, whirl_high, whirl_tensor, MeshGluing.gradeK_zip]

lemma highOut_reindex [Finite ι]
      {κ : Type} [Finite κ] (e : ι ≃ κ) (x y : StateSpace A t ι) :
    (x.reindex e).highOut (y.reindex e) = (x.highOut y).reindex e := by
  classical
  cases nonempty_fintype ι; cases nonempty_fintype κ
  rw [whirl_high, whirl_high, whirl_rel, gradeK_reindex]

lemma highOut_pile [Finite ι]
      {κ : Type} [Finite κ] (x y : κ → StateSpace A t ι) :
    (pile x).highOut (pile y) = pile (fun i => (x i).highOut (y i)) := by
  revert κ
  apply @nary_induction_fin
  · intros; exact thin.allEq ..
  intro κ _ _ i ih x y
  rw [Many.pile_peel i x, Many.pile_peel i y, Many.pile_peel i (fun j => (x j).highOut (y j)),
    highOut_reindex, highOut_tensor, ih]

end Rotor

theorem ComparatorLaw.of_prerequisites [Arena.Facts] [AmbientSpace.AmbientFacts] [CoreFacts] [TensorFacts]
    [AmbientSpace.GradeBaseFacts] [GradeFacts] [CodeFacts] [ActionFacts] : ComparatorLaw where
  sq_out := Rotor.sq_out
  tendsto_lowOut := Rotor.tendsto_lowOut
  localized_lowOut := Rotor.localized_lowOut
  lowOut_act := Rotor.lowOut_act
  lowOut_tensor := Rotor.lowOut_tensor
  lowOut_reindex := Rotor.lowOut_reindex
  lowOut_pile := Rotor.lowOut_pile
  tendsto_highOut := Rotor.tendsto_highOut
  localized_highOut := Rotor.localized_highOut
  highOut_act := Rotor.highOut_act
  highOut_tensor := Rotor.highOut_tensor
  highOut_reindex := Rotor.highOut_reindex
  highOut_pile := Rotor.highOut_pile

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
