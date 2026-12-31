module

public import OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion.Graph
public import OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion.Witness
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import OAI.Combinatorics.Langlands.GapSup

/-!
# Stats from tests

A test on any system of vertex blocks gives a monotone submodular statistic.
Set a baseline by amplifying some common noise.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion

namespace Test

open Combinatorics.Langlands

open scoped Classical
open Finset

variable {L I G K : Type*} [Lattice L] [BoundedOrder L] [Ranked L]
  [Add G] [Lattice K] [BoundedOrder K] [Ranked K]
  (t : Test L I G K)

theorem cost_nonneg : 0 ≤ t.cost := t.amb.scale_nonneg.trans t.le_cost

theorem row_bot (i g) : t.row i g ⊥ = ⊥ :=
  le_bot_iff.mp ((t.subordinate ..).trans_eq (map_bot _))

theorem row_mono (i g) : Monotone (t.row i g) := by
  intro x y h
  rw [← sup_eq_right, ← t.sup, sup_eq_right.mpr h]

theorem row_sup {J : Type*} (i g) (s : Finset J) (f : J → L) :
    t.row i g (s.sup f) = s.sup fun j => t.row i g (f j) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sup_empty] using t.row_bot i g
  | insert _ _ _ ih => rw [sup_insert, sup_insert, t.sup, ih]

theorem row_lip_cond (i g) (x y n) :
    gap (t.row i g x) (t.row i g y ⊔ t.amb n) ≤ t.cost * gap x (y ⊔ n) := by
  apply le_trans _ (t.lip i g x (y ⊔ n))
  apply gap_anti_right
  rw [t.sup]
  exact sup_le_sup le_rfl (t.subordinate ..)

theorem gap_amb (x y) : gap (t.amb x) (t.amb y) ≤ t.cost * gap x y := by
  rw [t.amb.gap_apply]
  exact mul_le_mul_of_nonneg_right t.le_cost (gap_nonneg ..)

def piece (u : I → L) (s : I → Option G) (i : I) : K :=
  (s i).elim ⊥ (fun g => t.row i g (u i))

theorem piece_le (u s i) : t.piece u s i ≤ t.amb (u i) := by
  unfold piece
  cases s i with
  | none => exact bot_le
  | some g => exact t.subordinate ..

theorem piece_mono {u v s s'} (hu : ∀ i, u i ≤ v i)
    (hs : ∀ i, s i = none ∨ s i = s' i) (i) :
    t.piece u s i ≤ t.piece v s' i := by
  unfold piece
  rcases hs i with h | h
  · rw [h]
    exact bot_le
  · rw [h]
    cases s' i with
    | none => exact le_rfl
    | some g => exact t.row_mono _ _ (hu i)

variable [Fintype I]

def block (u : I → L) (s : I → Option G) : K := univ.sup (t.piece u s)

def stat (n : L) (u : I → L) : Stat I G :=
  fun s => gap (t.block u s) (t.amb n)

theorem block_mono {u v} (hu : ∀ i, u i ≤ v i) (s) : t.block u s ≤ t.block v s :=
  sup_mono_fun (fun i _ => t.piece_mono hu (fun _ => Or.inr rfl) i)

def base (n : L) (u : I → L) (s : I → Option G) (i : I) : K :=
  (univ.erase i).sup (t.piece u s) ⊔ t.amb n

theorem base_mono (n) {u v s s'} (hu : ∀ i, u i ≤ v i)
    (hs : ∀ i, s i = none ∨ s i = s' i) (i) :
    t.base n u s i ≤ t.base n v s' i :=
  sup_le_sup (sup_mono_fun (fun j _ => t.piece_mono hu hs j)) le_rfl

private theorem block_update (u s i g) :
    t.block u (Function.update s i g) =
      g.elim ⊥ (fun g' => t.row i g' (u i)) ⊔ (univ.erase i).sup (t.piece u s) := by
  unfold block
  conv_lhs => rw [← insert_erase (mem_univ i), sup_insert]
  congr 1
  · rw [piece, Function.update_self]
  · refine sup_congr rfl fun j hj => ?_
    rw [piece, Function.update_of_ne (mem_erase.mp hj).1]
    rfl

theorem diff_stat (n u s i g) :
    diff (t.stat n u) s i g = gap (t.row i g (u i)) (t.base n u s i) := by
  unfold diff stat
  rw [t.block_update, t.block_update, Option.elim_none, bot_sup_eq, gap_chain,
    add_sub_cancel_right]
  rfl

theorem submod (n u) : Submod (t.stat n u) where
  init := gap_eq_zero.mpr (Finset.sup_le fun _ _ => bot_le)
  nonneg s i g := by rw [t.diff_stat]; exact gap_nonneg ..
  anti hs i g := by
    rw [t.diff_stat, t.diff_stat]
    exact gap_anti_right (t.base_mono n (fun _ => le_rfl) hs i) _

theorem diff_stat_le (n u s i g) :
    diff (t.stat n u) s i g ≤ t.cost * gap (u i) n := by
  rw [t.diff_stat]
  apply le_trans _ (t.gap_amb ..)
  exact (gap_mono_left (t.subordinate ..) _).trans (gap_anti_right le_sup_right _)

theorem stat_le (n u s) : t.stat n u s ≤ t.cost * vol L := by
  apply le_trans _ (t.gap_amb ⊤ ⊥)
  rw [map_top, map_bot]
  exact (gap_mono_left le_top _).trans (gap_anti_right bot_le _)

theorem correct {n : L} {v u} {D : ℝ} (hc : gap n ⊥ ≤ D)
    (hi : ∀ i, v i ≤ u i) (hl : ∑ i, gap (u i) (v i ⊔ n) ≤ D) (s) :
    |t.eval v s - rk (⊥ : K) - t.stat n u (some ∘ s)| ≤ t.cost * D := by
  have he : t.eval v s - rk (⊥ : K) = gap (t.block v (some ∘ s)) ⊥ := by
    rw [gap_eq, sup_bot_eq]
    rfl
  rw [he, stat, abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add', ← map_bot t.amb.toBoundedLatticeHom]
    apply (gap_triangle _ (t.amb n) _).trans
    exact add_le_add (gap_mono_left (t.block_mono hi _) _)
      ((t.gap_amb ..).trans (mul_le_mul_of_nonneg_left hc t.cost_nonneg))
  · apply (sub_le_sub le_rfl (gap_anti_right (bot_le (a := t.amb n)) _)).trans
    apply (gap_sup_cond_sub ..).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hl t.cost_nonneg)
    rw [mul_sum]
    exact sum_le_sum fun i _ => t.row_lip_cond i (s i) (u i) (v i) n

theorem stat_invar (n u s) (h : G) (k : I → G)
    (hk : ∀ i, k i = h ∨ u i = ⊥) :
    t.stat n u (fun i => (s i).map (· + k i)) = t.stat n u s := by
  obtain ⟨e, he, ha, hr⟩ := t.equivariant h
  have hb : e (t.block u s) = t.block u (fun i => (s i).map (· + k i)) := by
    rw [block, block, map_finset_sup]
    apply sup_congr rfl
    intro i _
    change e (t.piece u s i) = _
    simp only [piece]
    cases s i with
    | none => exact map_bot e
    | some g =>
      change e (t.row i g (u i)) = t.row i (g + k i) (u i)
      rw [hr]
      rcases hk i with hk | hk
      · rw [hk]
      · rw [hk, t.row_bot, t.row_bot]
  unfold stat
  rw [← hb]
  conv_lhs => rw [← ha, gap, ← map_inf, he, he]
  rfl

end Test

end OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion
