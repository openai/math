module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Grade
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.GradeSplit

/-!
# Grading piles

As in OAI.NumberTheory.Transcendence.Schanuel.Pad.Pop, via peel; here at finite level.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace StateCross

variable {ι : Type} {X Q K : ι → Type}

def grid (c : (i : ι) → X i ≃ Q i × K i) :
    (∀ i, X i) ≃ (∀ i, Q i) × (∀ i, K i) :=
  (Equiv.piCongrRight c).trans (Equiv.arrowProdEquivProdArrow ι Q K)

lemma grid_peel [DecidableEq ι] (c : (i : ι) → X i ≃ Q i × K i) (i : ι) :
    Cross (Equiv.piSplitAt i X) (grid c)
      (c i) (grid fun j : {j // j ≠ i} => c j)
      (Equiv.piSplitAt i Q) (Equiv.piSplitAt i K) := by
  intro a b u v
  funext k
  by_cases h : k = i
  · subst k; simp [grid, Equiv.piSplitAt]
  · simp [grid, Equiv.piSplitAt, h]

variable [Arena.Facts] [Digit] {A : Arena}

lemma grade_grid [fi : Finite ι] (c : (i : ι) → X i ≃ Q i × K i) (x : (i : ι) → A (X i)) :
    Arena.gradeQ (grid c) (packPi x) = packPi (fun i => Arena.gradeQ (c i) (x i)) ∧
    Arena.gradeK (grid c) (packPi x) = packPi (fun i => Arena.gradeK (c i) (x i)) := by
  induction ι, fi using nary_induction_fin with
  | empty => exact ⟨Subsingleton.elim .., Subsingleton.elim ..⟩
  | peel _ i ih =>
    obtain ⟨ihq,ihk⟩ := ih (fun j => c j) (fun j => x j)
    rw [packPi_splitAt x i, (grid_peel c i).gradeQ, (grid_peel c i).gradeK, ihq, ihk]
    constructor <;> symm <;> exact packPi_splitAt _ i

lemma grade_family {Y L H : Type} [Finite ι]
    (c : (i : ι) → X i ≃ Q i × K i) (d : Y ≃ L × H)
    (e : (∀ i, X i) ≃ Y) (l : (∀ i, Q i) ≃ L) (h : (∀ i, K i) ≃ H)
    (comm : ∀ a b, d (e (fun i => (c i).symm (a i,b i))) = (l a,h b))
    (x : (i : ι) → A (X i)) :
    Arena.gradeQ d (run e (packPi x)) = run l (packPi (fun i => Arena.gradeQ (c i) (x i))) ∧
    Arena.gradeK d (run e (packPi x)) = run h (packPi (fun i => Arena.gradeK (c i) (x i))) := by
  rw [Arena.gradeQ_run (grid c) d e l h comm, Arena.gradeK_run (grid c) d e l h comm,
    (grade_grid c x).1, (grade_grid c x).2]
  exact ⟨rfl,rfl⟩

end StateCross

namespace DigitBand

variable [Digit] [Arena.Facts] {A : Arena} {ι κ ν : Type} [Finite ν]

def rearrange (n : ℕ) : box (ν × (ι ⊕ κ)) n ⇝ box ((ν × ι) ⊕ (ν × κ)) n :=
  ((radial n).relabel (Equiv.prodSumDistrib ν ι κ)).toEquiv

def byRows (n : ℕ) : (ν → box ι n) ⇝ box (ν × ι) n :=
  (radial n).rows.symm.toEquiv

def byCol (n : ℕ) : box (ι ⊕ κ) n ≃ box ι n × box κ n :=
  (radial n).divide.toEquiv

omit [Arena.Facts] [Finite ν] in
lemma redistribute (n : ℕ) (a : ν → box ι n) (b : ν → box κ n) :
    byCol n ((byRows n ⨟ rearrange n) (fun i => (byCol n).symm (a i,b i))) =
      (byRows n a, byRows n b) := by
  apply (byCol n).eq_symm_apply.mp
  apply (rearrange n).eq_symm_apply.mp
  funext z
  rcases z with ⟨_,_ | _⟩ <;> rfl

lemma pair_pile (n : ℕ) (x : ν → A (box (ι ⊕ κ) n)) :
    (radial n).q (run (rearrange n) ((radial n).pile x)) =
      (radial n).pile (fun i => (radial n).q (x i)) ∧
    (radial n).k (run (rearrange n) ((radial n).pile x)) =
      (radial n).pile (fun i => (radial n).k (x i)) := by
  have g := StateCross.grade_family (fun _ => byCol n) (byCol n)
    (byRows n ⨟ rearrange n) (byRows n) (byRows n) (redistribute n) x
  rw [run_seq] at g
  exact g

end DigitBand

namespace StateSpace

namespace Grading

variable [Arena.Facts] [AmbientSpace.GradeBaseFacts] [CoreFacts] [TensorFacts]
variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]

lemma gradeQ_pile {ν : Type} [Finite ν] (x : ν → StateSpace A t (ι ⊕ κ)) :
    ((pile x).reindex (Equiv.prodSumDistrib ..)).gradeQ = pile fun i => (x i).gradeQ := by
  apply ext
  rw [val_gradeQ, val_reindex, val_pile, val_pile]
  simp only [val_gradeQ]
  have h (i) := AmbientSpace.holds_rep (x i).val
  refine (AmbientSpace.Tensor.holds_reindex (Equiv.prodSumDistrib ..)
    (AmbientSpace.holds_pile h)).gradeQ.unique
    ((AmbientSpace.holds_pile fun i => (h i).gradeQ).congr ?_)
  exact .of_forall fun n => (DigitBand.pair_pile n (fun i => (x i).val.rep n)).1.symm

lemma gradeK_pile {ν : Type} [Finite ν] (x : ν → StateSpace A t (ι ⊕ κ)) :
    ((pile x).reindex (Equiv.prodSumDistrib ..)).gradeK = pile fun i => (x i).gradeK := by
  apply ext
  rw [val_gradeK, val_reindex, val_pile, val_pile]
  simp only [val_gradeK]
  have h (i) := AmbientSpace.holds_rep (x i).val
  refine (AmbientSpace.Tensor.holds_reindex (Equiv.prodSumDistrib ..)
    (AmbientSpace.holds_pile h)).gradeK.unique
    ((AmbientSpace.holds_pile fun i => (h i).gradeK).congr ?_)
  exact .of_forall fun n => (DigitBand.pair_pile n (fun i => (x i).val.rep n)).2.symm

end Grading

theorem GradeLaw.of_prerequisites [Arena.Facts] [AmbientSpace.GradeBaseFacts]
    [CoreFacts] [TensorFacts] [AmbientSpace.AmbientFacts] : GradeLaw where
  sq_grade := Grading.sq_grade
  length_grade := Grading.length_grade
  split_swap := Grading.split_swap
  close_gradeQ := Grading.close_gradeQ
  localized_gradeQ := Grading.localized_gradeQ
  gradeQ_tensor := Grading.gradeQ_tensor
  close_gradeK := Grading.close_gradeK
  localized_gradeK := Grading.localized_gradeK
  gradeK_tensor := Grading.gradeK_tensor
  gradeQ_pile := Grading.gradeQ_pile
  gradeK_pile := Grading.gradeK_pile
  val_gradeQ := Grading.val_gradeQ
  val_gradeK := Grading.val_gradeK

end StateSpace
end OAI.NumberTheory.Transcendence.PeriodBounds
