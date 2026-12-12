module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Grade
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.GradeComplex
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.GradePile
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.FoldSpin
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.MotionBalance

/-!
# Two-register grading and block diagonal symmetry

As in OAI.NumberTheory.Transcendence.Schanuel.Pad.Pop and OAI.NumberTheory.Transcendence.Schanuel.GridAction.Balance.
Here we can use square-indexed balancing by the inverse.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace MeshGluing

open Equiv (sumSumSumComm)
open DigitBand

section Weave

variable [Digit] {A : Arena} {ι κ μ ν : Type}

variable (ι κ μ ν) in
lemma cross (n : ℕ) : StateCross.Cross
    ((gradeRel n (sumSumSumComm ι κ μ ν)).symm.trans (byCol n))
    (byCol n) (byCol n) (byCol n) (byCol n) (byCol n) := by
  intro m k j l
  rw [Equiv.symm_trans_apply, Equiv.symm_symm, ← Equiv.eq_symm_apply]
  funext i
  rcases i with (_|_)|(_|_) <;> rfl

open AmbientSpace.Tensor

variable [Arena.Facts] [A.FlagInterpolation] [A.Fold] {t : Therm}
  [Finite ι] [Finite κ] [Finite μ] [Finite ν]
variable [TensorFacts] [GradeFacts]

lemma gradeQ_zip (x : StateSpace A t (ι ⊕ κ)) (y : StateSpace A t (μ ⊕ ν)) :
    ((x.tensor y).reindex (sumSumSumComm ..)).gradeQ =
      x.gradeQ.tensor y.gradeQ := by
  apply ext
  simp only [val_gradeQ, val_reindex, val_tensor]
  have a := AmbientSpace.holds_rep x.val
  have b := AmbientSpace.holds_rep y.val
  refine (holds_reindex _ (holds_tensor a b)).gradeQ.unique
    ((holds_tensor a.gradeQ b.gradeQ).congr (.of_forall fun n => ?_))
  erw [DigitBand.stitch, DigitBand.stitch, ← run_seq]
  exact ((cross ι κ μ ν n).gradeQ (x.val.rep n) (y.val.rep n)).symm

lemma gradeK_zip (x : StateSpace A t (ι ⊕ κ)) (y : StateSpace A t (μ ⊕ ν)) :
    ((x.tensor y).reindex (sumSumSumComm ..)).gradeK =
      x.gradeK.tensor y.gradeK := by
  apply ext
  simp only [val_gradeK, val_reindex, val_tensor]
  have a := AmbientSpace.holds_rep x.val
  have b := AmbientSpace.holds_rep y.val
  refine (holds_reindex _ (holds_tensor a b)).gradeK.unique
    ((holds_tensor a.gradeK b.gradeK).congr (.of_forall fun n => ?_))
  erw [DigitBand.stitch, DigitBand.stitch, ← run_seq]
  exact ((cross ι κ μ ν n).gradeK (x.val.rep n) (y.val.rep n)).symm

end Weave

local notation:65 g:66 " ◫ " k:66 => Matrix.fromBlocks g 0 0 k

variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}
  {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

variable {g : Matrix ι ι ℝ} {h : Matrix κ κ ℝ}

def sideCode (n : ℕ) (p : Equiv.Perm (box ι n)) (q : Equiv.Perm (box κ n)) :
    Equiv.Perm (box (ι ⊕ κ) n) :=
  (byCol n).trans ((p.prodCongr q).trans (byCol n).symm)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
lemma sideCode_comm (n : ℕ) (p : Equiv.Perm (box ι n)) (q : Equiv.Perm (box κ n)) (a b) :
    byCol n (sideCode n p q ((byCol n).symm (a,b))) = (p a,q b) := by simp [sideCode]

variable [CodeFacts]

lemma side_witness (hg : |g.det| = 1) (hh : |h.det| = 1)
    {p q} (hp : BatchCode g p) (hq : BatchCode h q) :
    BatchCode (g ◫ h) (fun n => sideCode n (p n) (q n)) := by
  obtain ⟨J,a⟩ := hp
  obtain ⟨K,b⟩ := hq
  obtain ⟨L,l⟩ := CodeLaw.prod ι κ J K
  exact ⟨L, fun n => l hg hh (a n) (b n)⟩

variable [Arena.Facts] [AmbientSpace.AmbientFacts] [CoreFacts] [GradeFacts] [ActionFacts]

lemma unit_grades (hg : |g.det| = 1) (hh : |h.det| = 1) (x : StateSpace A t (ι ⊕ κ)) :
    (x.act (g ◫ h)).gradeQ = x.gradeQ.act g ∧
    (x.act (g ◫ h)).gradeK = x.gradeK.act h := by
  have a := AmbientSpace.holds_rep x.val
  have b := Spinning.holds_act (Mirror.det_join hg hh)
    (side_witness hg hh (batch_code hg) (batch_code hh)) a
  constructor
  · have f : AmbientSpace.Holds _ x.gradeQ.val := val_gradeQ x ▸ a.gradeQ
    apply ext; rw [val_gradeQ]
    refine b.gradeQ.unique ((Spinning.holds_act hg (batch_code hg) f).congr ?_)
    exact .of_forall fun n =>
      (Arena.gradeQ_run _ _ _ _ _ (sideCode_comm n (code g n) (code h n)) (x.val.rep n)).symm
  · have f : AmbientSpace.Holds _ x.gradeK.val := val_gradeK x ▸ a.gradeK
    apply ext; rw [val_gradeK]
    refine b.gradeK.unique ((Spinning.holds_act hh (batch_code hh) f).congr ?_)
    exact .of_forall fun n =>
      (Arena.gradeK_run _ _ _ _ _ (sideCode_comm n (code g n) (code h n)) (x.val.rep n)).symm

variable [TensorFacts]

lemma grades (hg : g.det ≠ 0) (hh : h.det ≠ 0) (x : StateSpace A t (ι ⊕ κ)) :
    (x.act (g ◫ h)).gradeQ = x.gradeQ.act g ∧
    (x.act (g ◫ h)).gradeK = x.gradeK.act h := by
  have g' : g⁻¹.det ≠ 0 := by simp [hg]
  have h' : h⁻¹.det ≠ 0 := by simp [hh]
  have a : (g ◫ h).det ≠ 0 := by rw [Matrix.det_fromBlocks_zero₂₁]; exact mul_ne_zero hg hh
  have b : (g⁻¹ ◫ h⁻¹).det ≠ 0 := by rw [Matrix.det_fromBlocks_zero₂₁]; exact mul_ne_zero g' h'
  have c : ((g ◫ h) ◫ (g⁻¹ ◫ h⁻¹)).det ≠ 0 := by
    rw [Matrix.det_fromBlocks_zero₂₁]
    exact mul_ne_zero a b
  have cross_mat : (g ◫ g⁻¹) ◫ (h ◫ h⁻¹) =
      Matrix.reindex (sumSumSumComm ..) (sumSumSumComm ..) ((g ◫ h) ◫ (g⁻¹ ◫ h⁻¹)) := by
    ext ((i|i)|(i|i)) ((j|j)|(j|j)) <;> rfl
  have both := unit_grades (Mirror.mirror hg) (Mirror.mirror hh)
    ((x.tensor x).reindex (sumSumSumComm ..))
  rw [cross_mat, act_reindex c, act_tensor a b,
    gradeQ_zip, gradeQ_zip, gradeK_zip, gradeK_zip, act_tensor hg g', act_tensor hh h'] at both
  exact ⟨(Mirror.inj both.1).1, (Mirror.inj both.2).1⟩

end MeshGluing

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
