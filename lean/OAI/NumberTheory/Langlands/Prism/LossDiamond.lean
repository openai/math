module

public import OAI.NumberTheory.Langlands.Prism.LossStep
import Mathlib.Tactic.Linarith

/-!
# Uncrossing identity for loss

Without pairwise comparability: the mixed difference of loss equals
the excess of the two sums, minus the sum of the individual excesses.
Assume the individual excesses finite, and the maximum tuple proper;
the excess of sums is then finite as well.

Proof via excess splitting in a diamond inside a single bump.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Prism

open Combinatorics.Langlands Langlands

variable {X : Type*} [Lattice X] [Ranked X] [BT X] [RankCC X] {o : X}
  {L : Type*} [CompleteLattice L] [Ranked L] {R : Prism L o}

section
omit [RankCC X]

lemma overlap_of_le (R : Prism L o) {a b : L} (h : a ≤ b) (w : PosReal) :
    R.overlap w a b = 0 :=
  (R.overlap_zero_iff_inf w).mpr (by
    rw [inf_eq_left.mpr h, inf_eq_left.mpr (R.rect_mono w h)])

lemma acute_of_le (R : Prism L o) {a b : L} (h : a ≤ b) : R.Acute a b :=
  acute_of_bound fun w => le_of_eq (R.overlap_of_le h w)

lemma excess_of_le (R : Prism L o) {a b : L} (h : a ≤ b) :
    R.excess a b = 0 := by
  simp [excess, R.overlap_of_le h]

end

/-- Diamond: add `b`, which first interacts with `a` or `u`. -/
lemma diamond {a u z b : L} (ha : a ≤ z) (hu : u ≤ z)
    (hma : z ⊓ b ≤ a) (hmu : z ⊓ b ≤ u)
    (hab : R.Acute a b) (hz : R.Acute z (a ⊔ b)) :
    R.Acute z (u ⊔ b) ∧ R.excess a b + R.excess z (a ⊔ b) =
      R.excess u b + R.excess z (u ⊔ b) := by
  have h := (R.acute_split_iff hma ha).mpr ⟨hab, hz⟩
  exact ⟨((R.acute_split_iff hmu hu).mp h).2,
    (h.excess_split hma ha).symm.trans (h.excess_split hmu hu)⟩

variable [CutOK L] {ι : Type*} [Fintype ι] {x u v : ι → L}

/-- Diamond contribution of a bump starting at an intersection. -/
private lemma diamond_bump {i : ι} (hp : R.Proper (x ⊔ v)) (hb : Bump i u v)
    (hm : x ⊓ v ≤ u) (hi : u i ≤ x i) (ha : R.Acute (x i) (v i))
    (hu : R.Acute (⨆ j, u j) (⨆ j, x j)) :
    R.Acute (⨆ j, v j) (⨆ j, x j) ∧
      R.excess (⨆ j, v j) (⨆ j, x j) - R.excess (⨆ j, u j) (⨆ j, x j) =
        R.excess (x i) (v i) + (R.loss (x ⊔ v) - R.loss (x ⊔ u)) -
          (R.loss v - R.loss u) := by
  have hbx : Bump i (x ⊔ u) (x ⊔ v) :=
    hb.map (fun j t => x j ⊔ t) (fun _ _ _ ht => sup_le_sup le_rfl ht)
  let z := ⨆ j, x j ⊔ u j
  have hzx : x i ≤ z :=
    le_trans le_sup_left (le_iSup (fun j => x j ⊔ u j) i)
  have hzu : (⨆ j, u j) ≤ z := iSup_mono fun _ => le_sup_right
  have hma : z ⊓ v i ≤ x i := calc
    _ ≤ z ⊓ (x ⊔ v) i := inf_le_inf le_rfl le_sup_right
    _ = (x ⊔ u) i := hp.indep.meet_single hbx.le i
    _ ≤ x i := sup_le le_rfl hi
  have hmu : z ⊓ v i ≤ ⨆ j, u j :=
    le_trans (le_trans (le_inf hma inf_le_right) (hm i)) (le_iSup _ _)
  have d := diamond hzx hzu hma hmu ha (hp.acute_bump hbx)
  rw [hb.join] at d
  have hm' : (⨆ j, v j) ⊓ (⨆ j, x j) ≤ ⨆ j, u j := by
    rw [inf_comm, hp.indep.meet le_sup_left le_sup_right]
    exact iSup_mono hm
  have h' : (⨆ j, u j) ⊔ (⨆ j, x j) = z :=
    (sup_comm ..).trans iSup_sup_eq.symm
  have hv := (R.acute_split_iff hm' (iSup_mono hb.le)).mpr
    ⟨hu, h'.symm ▸ d.1.symm⟩
  refine ⟨hv, ?_⟩
  rw [hv.excess_split hm' (iSup_mono hb.le), h', add_sub_cancel_left,
    hp.loss_bump hbx, (hp.mono le_sup_right).loss_bump hb,
    R.excess_comm (⨆ j, v j) z, eq_sub_iff_add_eq', ← d.2]
  rfl

/-- Uncrossing identity for addition loss. -/
theorem Proper.loss_uncross {y : ι → L} (hp : R.Proper (x ⊔ y))
    (ha : ∀ i, R.Acute (x i) (y i)) :
    R.Acute (⨆ i, x i) (⨆ i, y i) ∧
    R.loss (x ⊔ y) + R.loss (x ⊓ y) - R.loss x - R.loss y =
      R.excess (⨆ i, x i) (⨆ i, y i) - ∑ i, R.excess (x i) (y i) := by
  refine Bump.walk (show x ⊓ y ≤ y from inf_le_right) (fun z =>
    R.Acute (⨆ i, x i) (⨆ i, z i) ∧
    R.loss (x ⊔ z) + R.loss (x ⊓ y) - R.loss x - R.loss z =
      R.excess (⨆ i, x i) (⨆ i, z i) - ∑ i, R.excess (x i) (z i)) ?_ ?_
  · have h := iSup_mono (show x ⊓ y ≤ x from inf_le_left)
    refine ⟨(R.acute_of_le h).symm, ?_⟩
    rw [sup_eq_left.mpr inf_le_left, add_sub_cancel_left, sub_self, R.excess_comm,
      R.excess_of_le h, Finset.sum_eq_zero, sub_self]
    intro i _
    rw [R.excess_comm]
    exact R.excess_of_le inf_le_left
  rintro i u v hu hv hb hi hi' _ ⟨hu', ih⟩
  have hp' := hp.mono (sup_le_sup le_rfl (hv.right inf_le_right))
  have hui : u i ≤ x i := hi.trans_le inf_le_left
  have hm : x ⊓ v ≤ u :=
    le_trans (inf_le_inf le_rfl (hv.right inf_le_right)) (hu.left inf_le_right)
  obtain ⟨hv', hd⟩ := diamond_bump hp' hb hm hui (hi'.symm ▸ ha i) hu'.symm
  refine ⟨hv'.symm, ?_⟩
  have hs : ∑ j, R.excess (x j) (v j) - ∑ j, R.excess (x j) (u j) =
      R.excess (x i) (v i) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [R.excess_comm (x i) (u i), R.excess_of_le hui, sub_zero]
    · intro j _ hj
      rw [hb.eq hj, sub_self]
  rw [R.excess_comm] at ih ⊢
  linarith only [hs, hd, ih]

end OAI.NumberTheory.Langlands.Prism
