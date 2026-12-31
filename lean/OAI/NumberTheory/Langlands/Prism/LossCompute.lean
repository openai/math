module

public import OAI.NumberTheory.Langlands.Prism.LossStep
import Mathlib.Tactic.Linarith

/-!
# Computing prism addition loss by growing a tuple

A formula on subcollections with the correct increments equals loss.
In particular stabilization depth bounds add.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Prism

open Combinatorics.Langlands Langlands

open Filter Topology

variable {X : Type*} [Lattice X] [Ranked X] [BT X] [RankCC X] {o : X}
  {L : Type*} [CompleteLattice L] [Ranked L] (R : Prism L o)
  {ι : Type*} {x : ι → L}

section
variable {M : Type*} [PartialOrder M] [OrderBot M]

open Classical in
/-- Family supported on a finite subcollection. -/
def part (x : ι → M) (s : Finset ι) (i : ι) : M :=
  if i ∈ s then x i else ⊥

lemma part_mem {s : Finset ι} (x : ι → M) {i : ι} (h : i ∈ s) :
    part x s i = x i := ite_eq_left h

lemma part_le (x : ι → M) (s : Finset ι) : part x s ≤ x := by
  intro i; unfold part; split <;> simp

@[simp] lemma part_univ [Fintype ι] (x : ι → M) : part x Finset.univ = x := by
  ext; simp [part]

@[simp] lemma part_empty (x : ι → M) : part x ∅ = ⊥ := by
  ext; simp [part]

lemma part_bump [DecidableEq ι] (x : ι → M) (s : Finset ι) (i : ι) :
    Bump i (part x s) (part x (insert i s)) := by
  have he {j} (hj : j ≠ i) : part x s j = part x (insert i s) j := by simp [part, hj]
  refine ⟨?_, he⟩
  intro j
  by_cases hj : j = i
  · subst j
    rw [part_mem x (Finset.mem_insert_self i s)]
    exact part_le ..
  exact (he hj).le
end

omit [Ranked L] in
lemma iSup_part (x : ι → L) (s : Finset ι) : (⨆ i, part x s i) = s.sup x := by
  apply le_antisymm
  · refine iSup_le fun i => ?_
    unfold part
    split
    · exact Finset.le_sup ‹_›
    · exact bot_le
  · exact Finset.sup_le fun i hi => (part_mem x hi).symm.trans_le (le_iSup _ i)

variable [CutOK L] [Fintype ι]

lemma proper_iff_acute (hx : iSupIndep x) :
    R.Proper x ↔ ∀ (s : Finset ι) (i : ι), i ∉ s → R.Acute (s.sup x) (x i) := by
  classical
  constructor
  · intro hp s i _
    simpa only [iSup_part, part_mem x (Finset.mem_insert_self i s)] using
      (hp.mono (part_le _ _)).acute_bump (part_bump x s i)
  · intro h
    refine ⟨hx, ?_⟩
    suffices ∀ s, R.FiniteLoss (part x s) by simpa only [part_univ] using this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => rw [part_empty]; exact R.proper_bot.finiteLoss
    | insert i s hi ih =>
      refine ih.next_bump (part_bump x s i) ?_
      rw [iSup_part, part_mem x (Finset.mem_insert_self i s)]
      exact h s i hi

variable {R}

lemma Proper.loss_part_insert [DecidableEq ι] (hx : R.Proper x) (s : Finset ι) (i : ι) :
    R.loss (part x (insert i s)) = R.loss (part x s) + R.excess (s.sup x) (x i) := by
  rw [← sub_eq_iff_eq_add']
  simpa only [iSup_part, part_mem x (Finset.mem_insert_self i s)] using
    (hx.mono (part_le _ _)).loss_bump (part_bump x s i)

lemma Proper.loss_eq [DecidableEq ι] (hx : R.Proper x) (f : Finset ι → ℝ)
    (h₀ : f ∅ = 0)
    (h : ∀ s i, i ∉ s → f (insert i s) = f s + R.excess (s.sup x) (x i)) :
    R.loss x = f Finset.univ := by
  suffices ∀ s, R.loss (part x s) = f s by simpa only [part_univ] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => rw [part_empty, loss_bot, h₀]
  | insert i s hi ih => rw [hx.loss_part_insert, ih, h s i hi]

lemma Proper.deficit_eventually_eq (hx : R.Proper x) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ (s : Finset ι) (i : ι), i ∉ s → ∀ w : PosReal, D < w →
      R.overlap w (s.sup x) (x i) = R.excess (s.sup x) (x i))
    {w : PosReal} (hw : Fintype.card ι * D < w.val) :
    R.deficit w x = R.loss x := by
  classical
  refine le_antisymm (hx.deficit_le w) ?_
  suffices ∀ (s : Finset ι) (v : PosReal), s.card * D < v.val →
      R.loss (part x s) ≤ R.deficit v (part x s) by
    simpa using this Finset.univ w (by simpa using hw)
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    intro v hv
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hv
    obtain ⟨a, hD', ha⟩ := exists_between (lt_sub_iff_add_lt'.mpr hv)
    have ha' : s.card * D < v.val - a := by linarith only [ha]
    let d : PosReal := ⟨a, hD.trans_lt hD'⟩
    let b : PosReal := ⟨_, lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) hD) ha'⟩
    have hadd : d + b = v := Subtype.ext (add_sub_cancel _ _)
    have hb := part_bump x s i
    have hl := R.deficit_bump_stack d b hb ((hx.indep.mono (part_le _ _)).meet_single hb.le i)
    rw [iSup_part, part_mem x (Finset.mem_insert_self i s), h s i hi d hD', hadd] at hl
    rw [hx.loss_part_insert]
    exact (add_le_add (ih b ha') le_rfl).trans hl

end OAI.NumberTheory.Langlands.Prism
