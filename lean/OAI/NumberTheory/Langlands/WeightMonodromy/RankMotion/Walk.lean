module

public import OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion.API
import Mathlib.Tactic.Linarith
import OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion.BuildWitness
import OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion.Calculus
import OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion.Step

/-!
# Proof of rank motion theorem via a retention grid
-/

noncomputable section

/-!
## One retention cell

A walk step with smooth site laws gives a box mixture centered around a retention fraction.
Use the box estimate. The cost is entirely charged to increase of an adjusted potential
("credit") across the cell.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion.Witness

open Finset

variable {I G J : Type*} [Fintype I] [Fintype J]
  [AddCommGroup G] [Fintype G]
  {B E : ℝ} {t : (I → G) → ℝ}
  {q : I → FinLaw J}
  (W : Witness B E (fun i j => q i j) t)
  {S : I → Set G} {σ : I → FinLaw G}
  {x δ : ℝ} {k : J → G}

omit [Fintype I] [AddCommGroup G] [Fintype G] in
private theorem mix_absorb {L U A : Trial I G} {P : J → Trial I G}
    (hi : ∀ j, wt (P j) ∈ Set.Icc (wt L) (wt U))
    (ha : ∀ i g, wt A i g = (q i).expect (fun j => wt (P j) i g)) :
    Mix (fun i j => q i j) L U A P := by
  refine ⟨⟨?_, ?_⟩, hi, fun i g => (ha i g).trans ((q i).expect_univ _)⟩
  · intro i g
    rw [ha]
    exact (q i).le_expect fun j _ => (hi j).1 i g
  · intro i g
    rw [ha]
    exact (q i).expect_le fun j _ => (hi j).2 i g

-- One cell has retainments x, x+δ and x+2δ.
omit [Fintype I] in
private theorem mix_step (hδ : 0 ≤ δ) (hx : 0 ≤ x) (hy : x + 2 * δ ≤ 1)
    (hs : ∀ i, Smooth δ (S i) (σ i))
    (hk : ∀ i j, q i j ≠ 0 → k j ∈ S i) :
    Mix (fun i j => q i j) (retain x σ) (retain (x + 2 * δ) σ)
      (retain (x + δ) (fun i => step (q i) k (σ i)))
      (fun j => retain (x + δ) (fun i => masked (q i) k (σ i) j)) := by
  have hxm : x ≤ x + δ := le_add_of_nonneg_right hδ
  have hmy : x + δ ≤ x + 2 * δ := by linarith only [hδ]
  have hmin := hx.trans hxm
  have hmax := hmy.trans hy
  apply mix_absorb
  · intro j
    constructor
    · intro i g
      rw [wt_retain ⟨hx, hxm.trans hmax⟩, wt_retain ⟨hmin, hmax⟩]
      apply le_trans _ (mul_le_mul_of_nonneg_left
        ((hs i).masked_bound hδ _ _ (hk i) j g).1 hmin)
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ ((σ i).nonneg g)
      linarith only [mul_le_mul_of_nonneg_right hmax hδ]
    · intro i g
      rw [wt_retain ⟨hmin, hmax⟩, wt_retain ⟨hmin.trans hmy, hy⟩]
      apply (mul_le_mul_of_nonneg_left
        ((hs i).masked_bound hδ _ _ (hk i) j g).2 hmin).trans
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ ((σ i).nonneg g)
      linarith only [mul_le_mul_of_nonneg_right hmax hδ]
  · intro i g
    simp only [wt_retain ⟨hmin, hmax⟩, step_apply, FinLaw.expect_const_mul]

private theorem local_same (σ : I → FinLaw G) (k : J → G) (j : J)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    mean (W.d j) (retain x σ) =
      mean (W.d j) (retain x (fun i => masked (q i) k (σ i) j)) := by
  classical
  let f i : G → G := (· + if q i j = 0 then 0 else k j)
  have hf i : Function.Bijective (f i) := (Equiv.addRight _).bijective
  have h : retain x (fun i => masked (q i) k (σ i) j) =
      fun i => (retain x σ i).map (Option.map (f i)) :=
    funext fun i => retain_map hx (σ i) (hf i)
  rw [h, mean, mean, ← FinLaw.map_pi _ (fun i => Option.map (f i)), FinLaw.expect_map]
  exact FinLaw.expect_congr _ (fun s _ => (W.invariant j s (k j)).symm)

def slope (σ : I → FinLaw G) (x : ℝ) : ℝ :=
  dot (fun i g => σ i g) (grad W.r (retain x σ))

theorem slope_nonneg (σ x) : 0 ≤ W.slope σ x :=
  sum_nonneg fun i _ => sum_nonneg fun g _ =>
    mul_nonneg ((σ i).nonneg g) (W.sr.grad_nonneg ..)

theorem slope_le (σ x) : W.slope σ x ≤ B := by
  have hn : 0 ≤ fun i g => σ i g := fun i => (σ i).nonneg
  exact (W.dot_le hn zero_le_one (fun i => (σ i).sum_one_univ) _).trans_eq (one_mul _)

theorem drop_eq {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (σ : I → FinLaw G) :
    W.drop (retain x σ) (retain y σ) = (y - x) * (W.slope σ x - W.slope σ y) := by
  rw [drop, slope, slope, ← dot_sub]
  simp only [dot, Pi.sub_apply, wt_retain hx, wt_retain hy, ← sub_mul, mul_assoc, ← mul_sum]

/-- Adjusted potential; its increase across a cell pays for the oscillation there. -/
def credit (δ : ℝ) (σ : I → FinLaw G) (x : ℝ) : ℝ :=
  mean W.pot (retain x σ) - 8 * δ * W.slope σ x

theorem credit_bound (hδ : 0 ≤ δ) (σ x) :
    W.credit δ σ x ∈ Set.Icc (-(8 * δ * B)) E := by
  unfold credit
  have hn : 0 ≤ 8 * δ := mul_nonneg (by norm_num) hδ
  constructor
  · rw [← zero_sub]
    exact sub_le_sub (W.pot_nonneg (fun i => (q i).sum_one_univ) _)
      (mul_le_mul_of_nonneg_left (W.slope_le ..) hn)
  · exact (sub_le_self _ (mul_nonneg hn (W.slope_nonneg ..))).trans (W.pot_le _)

theorem cell (hδ : 0 ≤ δ) (hx : 0 ≤ x) (hy : x + 2 * δ ≤ 1)
    (hs : ∀ i, Smooth δ (S i) (σ i))
    (hk : ∀ i j, q i j ≠ 0 → k j ∈ S i) :
    |mean W.r (retain (x + δ) (fun i => step (q i) k (σ i))) -
     mean W.r (retain (x + δ) σ)| ≤ W.credit δ σ (x + 2 * δ) - W.credit δ σ x := by
  have hxm : x ≤ x + δ := le_add_of_nonneg_right hδ
  have hmy : x + δ ≤ x + 2 * δ := by linarith only [hδ]
  have hp := fun i => (q i).sum_one_univ
  apply (W.oscillation hp (mix_const hp
    ⟨retain_mono hx (hmy.trans hy) hxm σ,
      retain_mono (hx.trans hxm) hy hmy σ⟩)
    (mix_step hδ hx hy hs hk)
    (fun j => W.local_same σ k j ⟨hx.trans hxm, hmy.trans hy⟩)).trans_eq
  rw [W.drop_eq ⟨hx, hxm.trans (hmy.trans hy)⟩ ⟨hx.trans (hxm.trans hmy), hy⟩]
  unfold credit
  ring

end OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion.Witness

/-!
## Iterating on a fixed grid

Telescoping across all retention cells. Then iterating walk steps for the
*same* retention grid and finally returning to full retention.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion.Witness

open Finset

private def node (δ : ℝ) (l : ℕ) : ℝ := 1 - 2 * l * δ

private theorem node_bounds {δ : ℝ} {n : ℕ} (hδ : 0 ≤ δ) (h : 2 * n * δ ≤ 1)
    {l : ℕ} (hl : l ≤ n) :
    0 ≤ node δ l ∧ node δ l ≤ 1 ∧ 1 - node δ l ≤ 2 * n * δ := by
  have hn : 0 ≤ 2 * l * δ := mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hδ
  have hln : 2 * l * δ ≤ 2 * n * δ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl) zero_le_two) hδ
  exact ⟨sub_nonneg.mpr (hln.trans h), sub_le_self _ hn, by rwa [node, sub_sub_cancel]⟩

private theorem next_node (δ : ℝ) (l : ℕ) : node δ (l + 1) + 2 * δ = node δ l := by
  unfold node
  rw [Nat.cast_add, Nat.cast_one]
  ring

variable {I G J : Type*} [Fintype I] [Fintype J]
  [AddCommGroup G] [Fintype G]
  {B E : ℝ} {t : (I → G) → ℝ}
  {q : I → FinLaw J}
  (W : Witness B E (fun i j => q i j) t)
  {S : I → Set G} {σ : I → FinLaw G}
  {δ : ℝ} {n : ℕ} {k : J → G}

private def totalGrid (δ : ℝ) (n : ℕ) (σ : I → FinLaw G) : ℝ :=
  ∑ l ∈ range n, mean W.r (retain (node δ (l + 1) + δ) σ)

private theorem step_grid (hδ : 0 ≤ δ) (h : 2 * n * δ ≤ 1)
    (hs : ∀ i, Smooth δ (S i) (σ i))
    (hk : ∀ i j, q i j ≠ 0 → k j ∈ S i) :
    |W.totalGrid δ n (fun i => step (q i) k (σ i)) - W.totalGrid δ n σ| ≤
      E + 8 * δ * B := by
  rw [totalGrid, totalGrid, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b := ∑ l ∈ range n,
      (W.credit δ σ (node δ l) - W.credit δ σ (node δ (l + 1))))
  · apply sum_le_sum
    intro l hl
    rw [mem_range] at hl
    rw [← next_node δ l]
    exact W.cell hδ (node_bounds hδ h (Nat.succ_le_of_lt hl)).1
      ((next_node δ l).trans_le (node_bounds hδ h hl.le).2.1) hs hk
  · rw [sum_range_sub' (fun l => W.credit δ σ (node δ l)), ← sub_neg_eq_add]
    exact sub_le_sub (W.credit_bound hδ σ _).2 (W.credit_bound hδ σ _).1

private theorem after_grid (hδ : 0 ≤ δ) (h : 2 * n * δ ≤ 1)
    (hs : ∀ i, Smooth δ (S i) (σ i))
    (hk : ∀ i j, q i j ≠ 0 → k j ∈ S i) (R : ℕ) :
    |W.totalGrid δ n (fun i => after (q i) k (σ i) R) - W.totalGrid δ n σ| ≤
      R * (E + 8 * δ * B) := by
  induction R with
  | zero => simp only [after, sub_self, abs_zero, Nat.cast_zero, zero_mul, le_refl]
  | succ R ih =>
    apply (abs_sub_le _ (W.totalGrid δ n (fun i => after (q i) k (σ i) R)) _).trans
    rw [Nat.cast_succ, add_mul, one_mul]
    exact (add_le_add (W.step_grid hδ h (fun i => (hs i).after _ k R) hk) ih).trans_eq
      (add_comm ..)

private theorem full_grid (hδ : 0 ≤ δ) (h : 2 * n * δ ≤ 1)
    (σ : I → FinLaw G) :
    |n * mean W.r (retain 1 σ) - W.totalGrid δ n σ| ≤ n * (2 * n * δ * B) := by
  suffices |∑ l ∈ range n, (mean W.r (retain 1 σ) -
      mean W.r (retain (node δ (l + 1) + δ) σ))| ≤ ∑ _l ∈ range n, 2 * n * δ * B by
    simpa only [totalGrid, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] using this
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro l hl
  rw [mem_range] at hl
  obtain ⟨ha, _, hc⟩ := node_bounds hδ h (Nat.succ_le_of_lt hl)
  have hb := (next_node δ l).trans_le (node_bounds hδ h hl.le).2.1
  have hx : node δ (l + 1) + δ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨add_nonneg ha hδ, by linarith only [hb, hδ]⟩
  exact (W.retain_error hx σ).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hc, hδ]) W.total_nonneg)

theorem iterate (hδ : 0 ≤ δ) (hn : 0 < n) (h : 2 * n * δ ≤ 1)
    (hs : ∀ i, Smooth δ (S i) (σ i))
    (hk : ∀ i j, q i j ≠ 0 → k j ∈ S i) (R : ℕ) :
    |mean W.r (retain 1 σ) - mean W.r (retain 1 (fun i => after (q i) k (σ i) R))| ≤
      4 * n * δ * B + ((R : ℝ) / n) * (E + 8 * δ * B) := by
  let σ' i := after (q i) k (σ i) R
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  apply le_of_mul_le_mul_left _ hn'
  rw [mul_add, ← mul_assoc (n : ℝ) ((R : ℝ) / n), mul_div_cancel₀ _ hn'.ne']
  conv_lhs => lhs; rw [← abs_of_pos hn']
  rw [← abs_mul, mul_sub, abs_sub_comm]
  apply (abs_sub_le _ (W.totalGrid δ n σ') _).trans
  apply le_trans (add_le_add (W.full_grid hδ h σ') (abs_sub_le _ (W.totalGrid δ n σ) _))
  have he := W.full_grid hδ h σ
  rw [abs_sub_comm] at he
  exact (add_le_add le_rfl (add_le_add (W.after_grid hδ h hs hk R) he)).trans_eq (by ring)

end OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion.Witness

/-!
## Rank motion theorem

Assembly. Construct smooth starts independent of the graph; use the graph
to certify deterministic witnesses for all tests, run the iteration and
then condition the endpoints to guarantee the support conditions.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion

section

variable {L I J G : Type} [Fintype I] [Fintype J] [AddCommGroup G] [Fintype G]
  {q : I → FinLaw J}
  {S : I → Set G} {σ A Z : I → FinLaw G}
  {k : J → G} {R n : ℕ} {δ τ : ℝ}

private theorem endpoint {B E : ℝ} {f : (I → G) → ℝ}
    (W : Witness B E (fun i j => q i j) f)
    (hs : ∀ i, Smooth δ (S i) (σ i))
    (hk : ∀ i j, q i j ≠ 0 → k j ∈ S i)
    (ha : ∀ i g, (1 - τ) * A i g ≤ σ i g)
    (hz : ∀ i g, (1 - 2 * τ) * Z i g ≤ after (q i) k (σ i) R g)
    (ht0 : 0 ≤ τ) (ht1 : τ < 1 / 2)
    (hδ : 0 < δ) (hn : 0 < n) (hw : 2 * n * δ ≤ 1) :
    |(FinLaw.pi A).expect f - (FinLaw.pi Z).expect f| ≤
      (3 * τ + 4 * n * δ) * B + 2 * E + ((R : ℝ) / n) * (E + 8 * δ * B) := by
  have hc := abs_le.mp (W.mean_correct A)
  have hc' := abs_le.mp (W.mean_correct Z)
  have ha' := abs_le.mp (W.condition_error ⟨ht0, by linarith only [ht1]⟩ ha)
  have ht2 : 2 * τ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg zero_le_two ht0, by linarith only [ht1]⟩
  have hz' := abs_le.mp (W.condition_error ht2 hz)
  have hi := abs_le.mp (W.iterate hδ.le hn hw hs hk R)
  rw [abs_le]
  constructor <;> linarith only [hc, hc', ha', hz', hi]

private theorem close [Lattice L] [BoundedOrder L] [Ranked L] {v : I → L} {ε b : ℝ}
    (hg : Graph ε b v (fun i j => q i j))
    (hs : ∀ i, Smooth δ (S i) (σ i))
    (hk : ∀ i j, q i j ≠ 0 → k j ∈ S i)
    (ha : ∀ i g, (1 - τ) * A i g ≤ σ i g)
    (hz : ∀ i g, (1 - 2 * τ) * Z i g ≤ after (q i) k (σ i) R g)
    (ht0 : 0 ≤ τ) (ht1 : τ < 1 / 2)
    (hδ : 0 < δ) (hn : 0 < n) (hw : 2 * n * δ ≤ 1) :
    Close (loss ε b δ τ n R) v (FinLaw.pi A) (FinLaw.pi Z) := by
  intro K _ _ _ t
  obtain ⟨W⟩ := t.witness hg
  apply (endpoint W hs hk ha hz ht0 ht1 hδ hn hw).trans_eq
  unfold loss defect
  ring

end

public theorem walkTheorem : WalkTheorem := by
  intro L I G _ _ _ _ _ _ v S hS δ τ n M R hδ ht0 ht1 hn hw hc
  let := Fintype.ofFinite G
  have ht : τ < 1 := by linarith only [ht1]
  have ht2 : 2 * τ < 1 := by linarith only [ht1]
  choose σ hs hp using fun i => exists_seed (S i) (hS i) hδ.le ht0 hc
  choose A hshort ha using fun i => exists_conditioned ht (hp i)
  refine ⟨FinLaw.pi A, ?_, ?_⟩
  · intro s h i
    exact hshort i (s i) ((FinLaw.mem_support_pi A s).mp h i)
  · intro ε b J _ p hg k hk D _ z r hr hz
    let q (i) : FinLaw J :=
      FinLaw.ofFintype (p i) (fun j => (hg.prob i j).1) (hg.sum i)
    choose Z hend hend' using fun i => exists_conditioned ht2
      (prob_terminal (hp i) (q i) k (z i) R hr (hz i))
    refine ⟨FinLaw.pi Z, close (q := q) hg hs hk ha hend' ht0 ht1 hδ hn hw, ?_⟩
    intro s h i
    exact hend i (s i) ((FinLaw.mem_support_pi Z s).mp h i)

end OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion
