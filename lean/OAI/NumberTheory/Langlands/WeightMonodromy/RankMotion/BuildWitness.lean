module

public import OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion.Noise
public import OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion.Test.Rank
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion.Compare
import OAI.Combinatorics.Langlands.GapSup

/-!
# Building a witness from the graph

Local rank decompositions have low redundancy over the noise. Erasure plus
the price argument give the cone condition on all marginal increments.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion

open scoped Classical
open Finset

variable {L I G K J J' : Type*}

section Spare

variable [Fintype I] [Fintype J]

def tax (h : I → ℝ) : Stat I G := fun s => ∑ i, if s i = none then 0 else h i

theorem diff_tax (h : I → ℝ) (s : I → Option G) (i g) : diff (tax h) s i g = h i := by
  unfold diff tax
  rw [← sum_sub_distrib, sum_eq_single i]
  · simp only [Function.update_self, reduceCtorEq, ↓reduceIte, sub_zero]
  · intro j _ hj
    rw [Function.update_of_ne hj, Function.update_of_ne hj, sub_self]
  · exact fun hn => (hn (mem_univ _)).elim

theorem tax_le {h : I → ℝ} (hh : ∀ i, 0 ≤ h i) (s : I → Option G) :
    tax h s ≤ ∑ i, h i := by
  apply sum_le_sum
  intro i _
  split
  · exact hh i
  · exact le_rfl

def spare (ε : ℝ) (d : J → Stat I G) (h : I → ℝ) : Stat I G :=
  fun s => (1 + ε) * (∑ j, d j s) + 2 * tax h s

theorem diff_spare (ε : ℝ) (d : J → Stat I G) (h : I → ℝ) (s i g) :
    diff (spare ε d h) s i g = (1 + ε) * (∑ j, diff (d j) s i g) + 2 * h i := by
  rw [diff, spare, spare, add_sub_add_comm, ← mul_sub, ← sum_sub_distrib, ← mul_sub,
    ← diff, diff_tax]
  rfl

theorem submod_spare {ε : ℝ} (hε : 0 ≤ ε) {d : J → Stat I G} (hd : ∀ j, Submod (d j))
    {h : I → ℝ} (hh : ∀ i, 0 ≤ h i) : Submod (spare ε d h) where
  init := by
    simp only [spare, fun j => (hd j).init, tax, ↓reduceIte, sum_const_zero, mul_zero, add_zero]
  nonneg s i g := by
    rw [diff_spare]
    exact add_nonneg (mul_nonneg (add_nonneg zero_le_one hε)
      (sum_nonneg fun j _ => (hd j).nonneg ..)) (mul_nonneg zero_le_two (hh i))
  anti hs i g := by
    rw [diff_spare, diff_spare]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (sum_le_sum fun j _ => (hd j).anti hs ..) (add_nonneg zero_le_one hε)) le_rfl

end Spare

variable [Lattice L] [BoundedOrder L] [Ranked L]
  [Lattice K] [BoundedOrder K] [Ranked K] [AddGroup G]
  [Fintype I] [Fintype J] [Fintype J']
  {ε b : ℝ} {n : L} {v u : I → L}
  {P : Partner L I J} {Q : Partner L I J'} {h : I → ℝ}

namespace Test

open Combinatorics.Langlands

variable (t : Test L I G K)

/-- Local rank from the edges at one partner vertex. -/
def loc (n : L) (P : Partner L I J) (j : J) : Stat I G :=
  t.stat n (fun i => P.edge i j)

/-- Local decomposition doesn't overshoot much. -/
theorem sum_loc (hp : Adapted ε b n u P) (s) :
    ∑ j, t.loc n P j s ≤ t.stat n u s + t.cost * defect L ε b := by
  let w j := t.block (fun i => P.edge i j) s
  have hw : univ.sup w ≤ t.block u s :=
    Finset.sup_le fun j _ => t.block_mono (fun i => hp.left i j) _
  rw [← sub_le_iff_le_add']
  unfold stat loc
  apply (sub_le_sub le_rfl (gap_mono_left hw _)).trans
  apply le_trans (gap_redundancy_mono univ w (t.amb ∘ P.obs) (t.amb n) ?_)
  · rw [← map_finset_sup]
    simp only [Function.comp_apply, RankHom.gap_apply, ← mul_sum, ← mul_sub]
    exact mul_le_mul t.le_cost hp.redundancy (sub_nonneg.mpr (gap_sup_left ..)) t.cost_nonneg
  · intro j _
    apply le_trans _ le_sup_left
    exact Finset.sup_le fun i _ =>
      (t.piece_le ..).trans (t.amb.monotone (hp.right i j))

theorem selected (hp : Adapted ε b n u P)
    (s i g) (a : Finset J) :
    gap (t.row i g (a.sup (P.edge i))) (t.base n u s i)
      ≤ ∑ j ∈ a, diff (t.loc n P j) s i g := by
  rw [t.row_sup]
  apply (gap_sup_left ..).trans
  apply sum_le_sum
  intro j _
  rw [loc, t.diff_stat]
  exact gap_anti_right (t.base_mono n (fun i => hp.left i j) (fun _ => Or.inr rfl) i) _

theorem selection (hp : AdaptedPair ε b n v u P Q h)
    (s i g) (a : Finset J) (b' : Finset J')
    (hcov : 1 ≤ a.sum (P.share i) + b'.sum (Q.share i)) :
    diff (t.stat n u) s i g ≤
      (∑ j ∈ a, diff (t.loc n P j) s i g) +
      (∑ j ∈ b', diff (t.loc n Q j) s i g) + t.cost * h i := by
  rw [t.diff_stat]
  let slot := t.row i g (a.sup (P.edge i) ⊔ b'.sup (Q.edge i))
  apply (gap_triangle _ (slot ⊔ t.amb n) _).trans
  rw [add_comm]
  apply add_le_add
  · apply (gap_sup₂_left ..).trans
    rw [gap_eq_zero.mpr (show t.amb n ≤ t.base n u s i from le_sup_right), add_zero]
    unfold slot
    rw [t.sup]
    exact (gap_sup₂_left ..).trans
      (add_le_add (t.selected hp.main ..) (t.selected hp.spare ..))
  · exact (t.row_lip_cond ..).trans
      (mul_le_mul_of_nonneg_left (hp.local_loss i a b' hcov) t.cost_nonneg)

theorem cone (hε : 0 ≤ ε) (hp : AdaptedPair ε b n v u P Q h) (s i g) :
    Cone (P.share i) (diff (t.stat n u) s i g)
      (fun j => diff (t.loc n P j) s i g)
      (diff (spare ε (t.loc n Q) (fun i => t.cost * h i)) s i g) := by
  rw [diff_spare]
  exact cone_of_selection hε (mul_nonneg t.cost_nonneg (hp.local_nonneg i))
    (hp.main.cover i) (fun j => (hp.main.prob i j).1)
    (hp.spare.cover i) (fun j => (hp.spare.prob i j).2)
    (fun j => (t.submod ..).nonneg s i g)
    (t.selection hp s i g)

theorem spare_le (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hb : 1 ≤ b)
    (hp : AdaptedPair ε b n v u P Q h) (s) :
    spare ε (t.loc n Q) (fun i => t.cost * h i) s ≤
      t.stat n u s + 5 * (t.cost * defect L ε b) := by
  have ht : tax (fun i => t.cost * h i) s ≤ t.cost * defect L ε b := by
    apply (tax_le (fun i => mul_nonneg t.cost_nonneg (hp.local_nonneg i)) s).trans
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hp.budget t.cost_nonneg
  have hn := mul_nonneg t.cost_nonneg ((gap_nonneg ..).trans hp.cost)
  unfold spare
  linarith only [ht, mul_le_mul_of_nonneg_left (t.sum_loc hp.spare s) (add_nonneg zero_le_one hε),
    mul_le_mul_of_nonneg_left (t.stat_le n u s) hε,
    mul_le_mul_of_nonneg_left (defect_ge (L := L) hε hb) t.cost_nonneg,
    mul_le_mul_of_nonneg_right hε' hn]

theorem witness {p : I → J → ℝ} (hgraph : Graph ε b v p) :
    Nonempty (Witness (t.cost * (b * vol L)) (11 * (t.cost * defect L ε b)) p (t.eval v)) := by
  obtain ⟨⟨hε, hε'⟩, hb, u, A, _, side, P, J', _, Q, _, hcard, hc, rfl, hz, hs⟩ := hgraph
  obtain ⟨n, h, hp⟩ := exists_adaptedPair hε hb hcard hc hs
  refine ⟨{
    r := t.stat n u
    d := t.loc n P
    e := spare ε (t.loc n Q) (fun i => t.cost * h i)
    sr := t.submod ..
    sd := fun _ => t.submod ..
    se := submod_spare hε (fun _ => t.submod ..)
      (fun i => mul_nonneg t.cost_nonneg (hp.local_nonneg i))
    cap := fun i => t.cost * gap (u i) n
    cap_nonneg := fun _ => mul_nonneg t.cost_nonneg (gap_nonneg ..)
    total := ?_
    limit := t.diff_stat_le n u
    compare := t.cone hε hp
    small := ?_
    invariant := ?_
    start := rk (⊥ : K)
    correct := ?_
  }⟩
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hp.total t.cost_nonneg
  · intro s
    linarith only [t.sum_loc hp.main s, t.spare_le hε hε' hb hp s]
  · intro j s h₀
    apply t.stat_invar _ _ _ h₀ (fun i => if P.share i j = 0 then 0 else h₀)
    intro i
    split
    · exact Or.inr (hz i j ‹_›)
    · exact Or.inl rfl
  · intro s
    exact (t.correct hp.cost hp.incl hp.loss s).trans
      (le_mul_of_one_le_left (mul_nonneg t.cost_nonneg ((gap_nonneg ..).trans hp.cost))
        (by norm_num))

end Test

end OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion
