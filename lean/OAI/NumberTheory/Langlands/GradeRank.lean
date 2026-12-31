module

public import OAI.NumberTheory.Langlands.RelA.Distance
public import OAI.NumberTheory.Langlands.GradeBasic
public import OAI.NumberTheory.Langlands.Split.SplitLength
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Rank comparison through associated grading

Associated grading preserves lengths but need not preserve composition of relations.
We bound the discrepancy by the excess (nontransversality) at the graded middle term,
and deduce in particular subadditivity of graded defect.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] {X Y Z W : C} {ι κ : Type*}


open Finset

variable [Fintype ι] [LinearOrder ι]

/-- Sum increments along successive joins, without needing a predecessor convention. -/
theorem sum_inc_sup {Λ M : Type*} [SemilatticeSup Λ] [OrderBot Λ] [AddCommMonoid M]
    (F : ι → Λ) (v : Λ → M) (g : ι → M)
    (h : ∀ i, let p := (univ.filter (· < i)).sup F; g i + v p = v (F i ⊔ p)) :
    ∑ i, g i + v ⊥ = v (univ.sup F) := by
  suffices ∀ s : Finset ι, (∀ i ∈ s, ∀ j, j < i → j ∈ s) →
      ∑ i ∈ s, g i + v ⊥ = v (s.sup F) from this _ (by simp)
  intro s
  induction s using induction_on_max with
  | empty => simp
  | insert i s hi ih =>
    intro hs
    have hmem (j) : j ∈ s ↔ j < i :=
      ⟨hi j, fun hj => (mem_insert.mp (hs i (mem_insert_self ..) j hj)).resolve_left hj.ne⟩
    have hd : ∀ j ∈ s, ∀ k, k < j → k ∈ s :=
      fun j hj k hk => (hmem k).mpr (hk.trans (hi j hj))

    have he : s = univ.filter (· < i) := by ext; simp [hmem]
    rw [sum_insert (by simp [hmem]), add_assoc, ih hd, sup_insert, he]
    exact h i

namespace Grading

variable (G : Grading X Y ι) (H : Grading Z W ι) (ℓ : Length C ℝ)

theorem len_sum (A) : ∑ i, ℓ.sb ((G.cut i).push A) = ℓ.sb A := by
  have h := sum_inc_sup (fun i => (G.cut i).dom) (fun B => ℓ.sb (B ⊓ A))
    (fun i => ℓ.sb ((G.cut i).push A)) ?_
  · simpa [total] using h
  · intro i
    dsimp only
    rw [← G.ker, RelA.len_push, mulVal, Length.sb_bot, add_zero,
      sup_eq_left.mpr (G.cut i).ker_le_dom]

@[simp] theorem len_grSub (A) : ℓ.sb (G.grSub A) = ℓ.sb A := by
  rw [(G.stable_grSub A).len_eq]
  simp [len_sum]

include G in
theorem len_eq : ℓ Y = ℓ X := by simpa using G.len_grSub ℓ ⊤

theorem sbDist_grSub (A B) : ℓ.sbDist (G.grSub A) (G.grSub B) ≤ ℓ.sbDist A B :=
  ℓ.sbDist_nonexp G.grSub_mono (by simp) A B

@[simp] theorem len_grRel (R) : ℓ.sb (G.grRel H R).sb = ℓ.sb R.sb := by simp [sb_grRel]

theorem dist₁_grRel (R R') : (G.grRel H R).dist₁ ℓ (G.grRel H R') ≤ R.dist₁ ℓ R' := by
  unfold RelA.dist₁
  rw [sb_grRel, sb_grRel]
  exact sbDist_grSub ..


theorem rank_grRel (R) : (G.grRel H R).rank ℓ ≤ R.rank ℓ := by
  refine sub_le_sub ?_ ?_
  · simpa using ℓ.sb_mono (G.range_grRel_le H R)
  · simpa using ℓ.sb_mono (G.le_mulVal_grRel H R)

theorem le_defect_grRel (R : RelA X Z) : R.defect ℓ ≤ (G.grRel H R).defect ℓ := by
  simp only [RelA.defect, G.len_eq, H.len_eq]
  linarith [G.rank_grRel H ℓ R]

end Grading

namespace RelA

variable (ℓ : Length C ℝ) (R : RelA X Y) (S : RelA Y Z)

/-- Excess of a pair of composable relations. Sum of unmatched ambient length
and redundant intermediate length. -/
def excess : ℝ :=
  ℓ Y - ℓ.sb (S.dom ⊔ R.range) + ℓ.sb (S.ker ⊓ R.mulVal)

/-- Single-input analogue of excess. -/
def pushExcess (A : Sb X) : ℝ :=
  ℓ X - ℓ.sb (R.dom ⊔ A) + ℓ.sb (R.ker ⊓ A)

theorem excess_nonneg : 0 ≤ R.excess ℓ S :=
  add_nonneg (sub_nonneg.mpr (ℓ.sb_le _)) (ℓ.sb_nonneg _)

theorem pushExcess_nonneg (A) : 0 ≤ R.pushExcess ℓ A :=
  add_nonneg (sub_nonneg.mpr (ℓ.sb_le _)) (ℓ.sb_nonneg _)

theorem pushExcess_le (A) : R.pushExcess ℓ A ≤ ℓ X - R.rank ℓ := by
  rw [rank_eq_dom, sub_sub_eq_add_sub, add_sub_right_comm]
  exact add_le_add (sub_le_sub_left (ℓ.sb_mono le_sup_left) _) (ℓ.sb_mono inf_le_left)


theorem excess_le_left : R.excess ℓ S ≤ ℓ Y - R.rank ℓ := by
  rw [rank, sub_sub_eq_add_sub, add_sub_right_comm]
  exact add_le_add (sub_le_sub_left (ℓ.sb_mono le_sup_right) _) (ℓ.sb_mono inf_le_right)

theorem excess_le_right : R.excess ℓ S ≤ ℓ Y - S.rank ℓ := by
  rw [S.rank_eq_dom, sub_sub_eq_add_sub, add_sub_right_comm]
  exact add_le_add (sub_le_sub_left (ℓ.sb_mono le_sup_left) _) (ℓ.sb_mono inf_le_left)

theorem le_rank_seq_excess :
    R.rank ℓ + S.rank ℓ - ℓ Y + R.excess ℓ S ≤ (R ≫ᵣ S).rank ℓ := by
  rw [excess, rank, S.rank_eq_dom, rank, range_seq, mulVal_seq]
  have hm : ℓ.sb (S.dom ⊓ R.mulVal) ≤ ℓ.sb R.mulVal := ℓ.sb_mono inf_le_right
  have hk : ℓ.sb (S.ker ⊓ R.range) ≤ ℓ.sb S.ker := ℓ.sb_mono inf_le_left
  linarith [S.len_push ℓ R.mulVal, S.len_push ℓ R.range, ℓ.modular S.dom R.range]


open bip in
theorem pushExcess_prod : ((refl X).prod S).pushExcess ℓ R.sb = R.excess ℓ S := by
  have hp (A : Sb Y) : (@snd _ X Y).pull A = (⊤ : Sb X).prod A := by ext; simp
  have hs : ((refl X).prod S).dom ⊔ R.sb = (⊤ : Sb X).prod (S.dom ⊔ R.range) := by
    simp only [dom_prod, dom_refl, ← hp]
    rw [sup_comm, sup_comm S.dom R.range, R.range_eq, Mor.pull_sup_push]
  have hk : ((refl X).prod S).ker ⊓ R.sb = (⊥ : Sb X).prod (S.ker ⊓ R.mulVal) := by
    ext
    simp only [ker_prod, ker_refl, Sb.mem_inf, Sb.mem_prod, Sb.mem_bot, mem_sb,
      mem_mulVal, and_assoc]
    exact and_congr_right fun h => by rw [h]
  rw [pushExcess, hs, hk, excess]
  simp

variable (A : Sb X)

theorem range_onSb_top : (R.onSb A ⊤).range = R.push A := by
  simpa using R.onSb_push A ⊤ ⊤

theorem ker_onSb_top : (R.onSb A ⊤).ker = R.ker ⊓ A := by ext; simp [mem_ker]

theorem dom_onSb_le (B) : (R.onSb A B).dom ≤ A := fun _ ⟨_, h⟩ => h.2.1

theorem len_push' : ℓ.sb (R.push A) + ℓ.sb (R.ker ⊓ A) =
    ℓ.sb A + ℓ.sb R.sb - ℓ.sb (R.dom ⊔ A) := by
  rw [len_push, len_eq_dom]
  linarith [ℓ.modular R.dom A]

end RelA

namespace Grading

variable {U V : C} (G : Grading X Y ι) (H : Grading Z W ι) (K : Grading U V ι)
  (ℓ : Length C ℝ) (R : RelA X Z) (S : RelA Z U)

/-- The error in commuting associated grading with push is paid by the
increase in excess. Grade the relation restricted on the left; its new range
is inside both candidates. -/
theorem sbDist_push_excess (A) :
    ℓ.sbDist (H.grSub (R.push A)) ((G.grRel H R).push (G.grSub A)) ≤
      (G.grRel H R).pushExcess ℓ (G.grSub A) - R.pushExcess ℓ A := by
  let T := G.grRel H (R.onSb A ⊤)
  have hd : T.dom ≤ G.grSub A :=
    (G.dom_grRel_le H _).trans (G.grSub_mono (R.dom_onSb_le ..))
  have ht : T ≤ G.grRel H R := G.grRel_mono H (R.onSb_le ..)
  have hr : T.range ≤ H.grSub (R.push A) ⊓ (G.grRel H R).push (G.grSub A) :=
    le_inf (by simpa [RelA.range_onSb_top] using G.range_grRel_le H (R.onSb A ⊤))
      (fun _ ⟨_, h⟩ => ⟨_, hd ⟨_, h⟩, ht h⟩)
  have hk : T.ker ≤ (G.grRel H R).ker ⊓ G.grSub A :=
    le_inf (RelA.ker_mono ht) (T.ker_le_dom.trans hd)

  have he : ℓ.sb T.range + ℓ.sb T.ker = ℓ.sb (R.push A) + ℓ.sb (R.ker ⊓ A) := by
    rw [← T.len_eq_range, len_grRel, RelA.len_eq_range, RelA.range_onSb_top,
      RelA.ker_onSb_top]
  have he' := (G.grRel H R).len_push' ℓ (G.grSub A)
  rw [len_grRel, len_grSub] at he'
  rw [Length.sbDist_eq, len_grSub, RelA.pushExcess, RelA.pushExcess, G.len_eq]
  linarith only [he, he', R.len_push' ℓ A, ℓ.sb_mono hr, ℓ.sb_mono hk]

theorem sbDist_push (A) :
    ℓ.sbDist (H.grSub (R.push A)) ((G.grRel H R).push (G.grSub A)) ≤
      (G.grRel H R).defect ℓ :=
  (G.sbDist_push_excess H ℓ R A).trans ((sub_le_self _ (R.pushExcess_nonneg ..)).trans
    (((G.grRel H R).pushExcess_le ..).trans ((G.grRel H R).src_le_defect ℓ)))

theorem dist₁_seq_excess :
    (G.grRel K (R ≫ᵣ S)).dist₁ ℓ (G.grRel H R ≫ᵣ H.grRel K S) ≤
      (G.grRel H R).excess ℓ (H.grRel K S) - R.excess ℓ S := by
  have h := (G.prod H).sbDist_push_excess (G.prod K) ℓ ((RelA.refl X).prod S) R.sb
  rw [grRel_prod, grRel_refl, ← RelA.sb_seq, ← sb_grRel, ← sb_grRel, ← RelA.sb_seq,
    RelA.pushExcess_prod, RelA.pushExcess_prod] at h
  exact h


theorem dist₁_seq_left :
    (G.grRel K (R ≫ᵣ S)).dist₁ ℓ (G.grRel H R ≫ᵣ H.grRel K S) ≤
      (G.grRel H R).defect ℓ :=
  (G.dist₁_seq_excess H K ℓ R S).trans ((sub_le_self _ (R.excess_nonneg ..)).trans
    ((RelA.excess_le_left ..).trans (RelA.tgt_le_defect ..)))

theorem dist₁_seq_right :
    (G.grRel K (R ≫ᵣ S)).dist₁ ℓ (G.grRel H R ≫ᵣ H.grRel K S) ≤
      (H.grRel K S).defect ℓ :=
  (G.dist₁_seq_excess H K ℓ R S).trans ((sub_le_self _ (R.excess_nonneg ..)).trans
    ((RelA.excess_le_right ..).trans (RelA.src_le_defect ..)))

/-- Subadditivity of graded defect. -/
theorem defect_seq :
    (G.grRel K (R ≫ᵣ S)).defect ℓ ≤
      (G.grRel H R).defect ℓ + (H.grRel K S).defect ℓ := by
  refine ((G.grRel K (R ≫ᵣ S)).defect_le ℓ (G.grRel H R ≫ᵣ H.grRel K S)).trans ?_
  unfold RelA.defect
  linarith [G.dist₁_seq_excess H K ℓ R S, R.excess_nonneg ℓ S,
    (G.grRel H R).le_rank_seq_excess ℓ (H.grRel K S)]

end Grading
end OAI.NumberTheory.Langlands
