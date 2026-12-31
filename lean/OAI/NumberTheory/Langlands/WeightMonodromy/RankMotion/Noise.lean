module

public import OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion.Graph
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import OAI.Combinatorics.Langlands.GapSup

/-!
# Noise and erasure

Pay for one common nuisance. This controls redundancy and converts global
detection by selected edges to local detection with summable errors.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion

open Combinatorics.Langlands

open Finset

variable {L I J J' A : Type*} [Lattice L] [BoundedOrder L] [Ranked L]
variable {ε b : ℝ} {v u : I → L}

/-- Error over all sides. -/
def defect (L : Type*) [Lattice L] [BoundedOrder L] [Ranked L] (ε b : ℝ) : ℝ :=
  (b + 3) ^ 2 * ε * vol L

theorem defect_ge (hε : 0 ≤ ε) (hb : 1 ≤ b) : ε * vol L ≤ defect L ε b :=
  mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hε (by nlinarith)) vol_nonneg

structure Adapted [Fintype J] (ε b : ℝ) (n : L) (u : I → L) (P : Partner L I J) : Prop where
  left : ∀ i j, P.edge i j ≤ u i
  right : ∀ i j, P.edge i j ≤ P.obs j
  prob : ∀ i j, P.share i j ∈ Set.Icc 0 ε
  cover : ∀ i, ∑ j, P.share i j = 1
  redundancy : ∑ j, gap (P.obs j) n - gap (univ.sup P.obs) n ≤ defect L ε b

structure AdaptedPair [Fintype I] [Fintype J] [Fintype J']
    (ε b : ℝ) (n : L) (v u : I → L)
    (P : Partner L I J) (Q : Partner L I J') (h : I → ℝ) : Prop where
  main : Adapted ε b n u P
  spare : Adapted ε b n u Q
  cost : gap n ⊥ ≤ defect L ε b
  total : ∑ i, gap (u i) n ≤ b * vol L
  incl : ∀ i, v i ≤ u i
  loss : ∑ i, gap (u i) (v i ⊔ n) ≤ defect L ε b
  local_nonneg : ∀ i, 0 ≤ h i
  local_loss : ∀ (i) (s : Finset J) (t : Finset J'),
    1 ≤ s.sum (P.share i) + t.sum (Q.share i) →
    gap (u i) ((s.sup (P.edge i) ⊔ t.sup (Q.edge i)) ⊔ n) ≤ h i
  budget : ∑ i, h i ≤ defect L ε b

/-- Detection passes to a lower bound on the rank over noise. -/
private theorem over_noise {n x : L}
    (hc : gap n ⊥ ≤ (b + 2) * (ε * vol L))
    (hd : gap ⊤ x ≤ ε * vol L) :
    vol L - gap x n ≤ (b + 3) * (ε * vol L) := by
  unfold vol at *
  linarith only [gap_triangle ⊤ x n, gap_triangle ⊤ n ⊥, hc, hd]

/-- Detection passes to all sites with summable error. -/
private theorem side_loss {a : Finset I} {n : L}
    (hc : gap n ⊥ ≤ (b + 2) * (ε * vol L))
    (ht : ∑ i ∈ a, gap (u i) n ≤ vol L)
    (hi : ∀ i, v i ≤ u i) (hd : gap ⊤ (a.sup v) ≤ ε * vol L) :
    ∑ i ∈ a, gap (u i) (v i ⊔ n) ≤ (b + 3) * (ε * vol L) := by
  apply le_trans _ (over_noise hc hd)
  apply le_trans _ (sub_le_sub ht (gap_sup_left ..))
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  rw [le_sub_iff_add_le, ← gap_chain, sup_eq_left.mpr (hi i)]

variable [Fintype J] [Fintype J']
variable {P : Partner L I J} {Q : Partner L I J'} {a : Finset I}

private theorem GoodSide.detect_main (h : GoodSide ε v u P Q a) :
    gap ⊤ (univ.sup P.obs) ≤ ε * vol L := by
  have he := h.erasure (fun _ => univ) (fun _ => ∅) (fun i hi => by
    rw [h.main.cover i hi, sum_empty, add_zero])
  apply le_trans (gap_anti_right _ _) he
  apply Finset.sup_le
  intro i hi
  rw [sup_empty, sup_bot_eq]
  exact Finset.sup_mono_fun (fun j _ => h.main.right i hi j)

theorem GoodSide.symm (h : GoodSide ε v u P Q a) : GoodSide ε v u Q P a := by
  refine ⟨h.noise, h.incl, h.detect, h.spare, h.main, fun s t hc => ?_⟩
  simpa only [sup_comm] using h.erasure t s (fun i hi => (hc i hi).trans_eq (add_comm ..))

private theorem per_le_defect (hε : 0 ≤ ε) (hb : 1 ≤ b) :
    (b + 3) * (ε * vol L) ≤ defect L ε b := by
  rw [defect, mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (mul_nonneg hε vol_nonneg)

variable {side : A → Finset I}

private theorem makeAdapted [Nonempty A] {n : L}
    (hε : 0 ≤ ε) (hb : 1 ≤ b) (hcover : ∀ i, ∃ a, i ∈ side a)
    (hs : ∀ a, GoodSide ε v u P Q (side a))
    (hc : gap n ⊥ ≤ (b + 2) * (ε * vol L))
    (ht : ∑ j, gap (P.obs j) n ≤ vol L) :
    Adapted ε b n u P := by
  choose a ha using hcover
  refine ⟨fun i => (hs _).main.left i (ha i), fun i => (hs _).main.right i (ha i),
    fun i => (hs _).main.prob i (ha i), fun i => (hs _).main.cover i (ha i), ?_⟩
  obtain ⟨a₀⟩ := ‹Nonempty A›
  exact (sub_le_sub ht le_rfl).trans
    ((over_noise hc (hs a₀).detect_main).trans (per_le_defect hε hb))

variable [Fintype A]

private theorem common_noise [Nonempty A]
    (hε : 0 ≤ ε) (hcard : Fintype.card A ≤ b)
    (hs : ∀ a, GoodSide ε v u P Q (side a)) :
    ∃ n : L,
      gap n ⊥ ≤ (b + 2) * (ε * vol L) ∧
      (∀ a, ∑ i ∈ side a, gap (u i) n ≤ vol L) ∧
      (∑ j, gap (P.obs j) n ≤ vol L) ∧ (∑ j, gap (Q.obs j) n ≤ vol L) := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  obtain ⟨p, cp, tp⟩ := (hs a₀).main.noise
  obtain ⟨q, cq, tq⟩ := (hs a₀).spare.noise
  choose r cr tr using fun a => (hs a).noise
  refine ⟨univ.sup r ⊔ (p ⊔ q), ?_, ?_, ?_, ?_⟩
  · have c : gap (univ.sup r) ⊥ ≤ b * (ε * vol L) := by
      apply (gap_sup_left ..).trans
      apply (sum_le_sum (fun a _ => cr a)).trans
      rw [sum_const, card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (mul_nonneg hε vol_nonneg)
    apply (gap_sup₂_left ..).trans
    rw [add_mul, two_mul]
    exact add_le_add c ((gap_sup₂_left ..).trans (add_le_add cp cq))
  · intro a
    apply le_trans _ (tr a)
    exact sum_le_sum fun _ _ => gap_anti_right ((le_sup (mem_univ a)).trans le_sup_left) _
  · apply le_trans _ tp
    exact sum_le_sum fun _ _ => gap_anti_right (le_sup_left.trans le_sup_right) _
  · apply le_trans _ tq
    exact sum_le_sum fun _ _ => gap_anti_right (le_sup_right.trans le_sup_right) _

variable [Fintype I]

private theorem sum_le_of_cover
    (hcover : ∀ i, ∃ a, i ∈ side a)
    (hcard : Fintype.card A ≤ b)
    {f : I → ℝ} {M : ℝ} (hf : ∀ i, 0 ≤ f i) (hM : 0 ≤ M)
    (ht : ∀ a, ∑ i ∈ side a, f i ≤ M) :
    ∑ i, f i ≤ b * M := by
  classical
  calc
    _ ≤ ∑ a, ∑ i ∈ side a, f i := by
      choose g hg using hcover
      rw [← sum_fiberwise _ g]
      refine sum_le_sum fun a _ => sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hf i)
      intro i hi
      rw [← (mem_filter.mp hi).2]
      exact hg i
    _ ≤ ∑ _a : A, M := sum_le_sum fun a _ => ht a
    _ ≤ _ := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard hM

private theorem global_loss {n : L}
    (hε : 0 ≤ ε) (hb : 1 ≤ b)
    (hcard : Fintype.card A ≤ b)
    (hcover : ∀ i, ∃ a, i ∈ side a)
    (hc : gap n ⊥ ≤ (b + 2) * (ε * vol L))
    (ht : ∀ a, ∑ i ∈ side a, gap (u i) n ≤ vol L)
    (hi : ∀ i, v i ≤ u i) (hd : ∀ a, gap ⊤ ((side a).sup v) ≤ ε * vol L) :
    ∑ i, gap (u i) (v i ⊔ n) ≤ defect L ε b := by
  have h0 : 0 ≤ (b + 3) * (ε * vol L) :=
    mul_nonneg (by linarith only [hb]) (mul_nonneg hε vol_nonneg)
  apply le_trans (sum_le_of_cover hcover hcard (fun _ => gap_nonneg ..) h0
    (fun a => side_loss hc (ht a) hi (hd a)))
  rw [defect, pow_two, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) h0

theorem exists_adaptedPair [Nonempty A]
    (hε : 0 ≤ ε) (hb : 1 ≤ b)
    (hcard : Fintype.card A ≤ b)
    (hcover : ∀ i, ∃ a, i ∈ side a)
    (hs : ∀ a, GoodSide ε v u P Q (side a)) :
    ∃ n h, AdaptedPair ε b n v u P Q h := by
  classical
  obtain ⟨n, hc, ht, htp, htq⟩ := common_noise hε hcard hs
  have hp := makeAdapted hε hb hcover hs hc htp
  have hq := makeAdapted hε hb hcover (fun a => (hs a).symm) hc htq
  have hi (i) : v i ≤ u i := by
    obtain ⟨a, ha⟩ := hcover i
    exact (hs a).incl _ ha
  -- Take worst selections at each site and apply erasure.
  let admissible i := univ.filter fun s : Finset J × Finset J' =>
    1 ≤ s.1.sum (P.share i) + s.2.sum (Q.share i)
  have hne i : (admissible i).Nonempty :=
    ⟨(univ, ∅), mem_filter.mpr ⟨mem_univ _, by rw [hp.cover, sum_empty, add_zero]⟩⟩
  let seen i (s : Finset J × Finset J') := s.1.sup (P.edge i) ⊔ s.2.sup (Q.edge i)
  choose t tm tw using fun i => (admissible i).exists_max_image
    (fun s => gap (u i) (seen i s ⊔ n)) (hne i)
  refine ⟨n, fun i => gap (u i) (seen i (t i) ⊔ n), hp, hq, ?_, ?_, hi, ?_,
    fun _ => gap_nonneg .., ?_, ?_⟩
  · apply hc.trans
    apply le_trans _ (per_le_defect hε hb)
    exact mul_le_mul_of_nonneg_right (by linarith only) (mul_nonneg hε vol_nonneg)
  · exact sum_le_of_cover hcover hcard (fun _ => gap_nonneg ..) vol_nonneg ht
  · exact global_loss hε hb hcard hcover hc ht hi (fun a => (hs a).detect)
  · intro i s t' had
    exact tw i (s, t') (mem_filter.mpr ⟨mem_univ _, had⟩)
  · apply global_loss (v := fun i => seen i (t i)) hε hb hcard hcover hc ht
    · intro i
      exact sup_le (Finset.sup_le fun j _ => hp.left i j)
        (Finset.sup_le fun j _ => hq.left i j)
    · exact fun a => (hs a).erasure _ _ (fun i _ => (mem_filter.mp (tm i)).2)

end OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion
