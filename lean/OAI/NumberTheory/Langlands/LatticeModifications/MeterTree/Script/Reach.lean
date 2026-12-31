module

public import OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.Film
import Mathlib.Tactic.Linarith

/-!
# Compiling a playscript: local operations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MeterTree

open Digit Rates

variable {T : MeterTree} {p : ℕ} [Fact p.Prime]
  {V : Type} [AddCommGroup V] [Module (AinfC p) V] [Module ℚ V]

variable (T p V) in
/-- All data for a ready meter play. -/
structure Script where
  C : T.Coil
  R : Reserve
  D : T.Dial
  b : T.Ticket
  s : ℝ
  L : ℕ
  U : T.Row → Submodule (AinfC p) V
  X : T.Row → Submodule (AinfC p) V
  I : T.Row → ℝ
  Y : T.Row → Submodule (AinfC p) V
  Z : T.Lane → T.Path → Fin (T.B+1) → Submodule (AinfC p) V
  fit : Fits D R L
  rows : Feed C R D b s L U X I Y
  ins : Insert C R b s L U I Y Z

namespace Script

variable (S : Script T p V)

/-- Tiles reachable, matrix and excess. -/
def Reach (x : T.Row → Tile p V) (M : Matrix T.Row T.Row ℚ) (c : ℝ) : Prop :=
  ∃ w : T.Row → ℝ, Play S.s S.U (fun i => ⟨0, S.X i, w i⟩) x M (c + ∑ i, (x i).t * S.I i)

variable {S} {x y : T.Row → Tile p V} {M : Matrix T.Row T.Row ℚ} {c : ℝ}

private theorem add_ledger (j : T.Row) (t : ℝ)
    (hj : (y j).t = (x j).t + t) (hk : ∀ k, k ≠ j → (x k).t = (y k).t) :
    ∑ i, (y i).t * S.I i = (∑ i, (x i).t * S.I i) + t * S.I j := by
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · rw [hj]; ring
  · exact fun k _ h => by rw [hk k h, sub_self]
  · simp

lemma Reach.weaken (h : S.Reach x M c) (g : ∀ i, Tile.Weakens S.s (S.U i) (x i) (y i)) :
    S.Reach y M c := by
  obtain ⟨w, h⟩ := h
  have := h.trans (.weaken g)
  refine ⟨w, ?_⟩
  simpa only [one_mul, add_zero, fun i => (g i).temp] using this

lemma Reach.heat (h : S.Reach x M c) (i) (t) (gi : HeatStep (S.U i) (x i) (y i) (S.I i) t)
    (g : ∀ k, k ≠ i → x k = y k) : S.Reach y M c := by
  obtain ⟨w, h⟩ := h
  have := h.trans (.heat i gi g)
  rw [one_mul] at this
  refine ⟨w, ?_⟩
  rw [add_ledger i t gi.temp (fun k hk => by rw [g k hk]), ← add_assoc]
  exact this

lemma Reach.move (h : S.Reach x M c) {i j : T.Row} {t δ d : ℝ} {a : ℚ} (ne : i ≠ j)
    (g : MoveStep S.s (S.U i) (S.U j) (x i) (x j) (y i) (y j) a (S.I j + δ) d t)
    (same : ∀ k, k ≠ i → k ≠ j → x k = y k) :
    S.Reach y (Matrix.transvection j i a * M) (c + (t * δ + S.s * d)) := by
  obtain ⟨w, h⟩ := h
  refine ⟨w, ?_⟩
  rw [add_ledger j t g.temp_h]
  · convert h.trans (.move ne g same) using 1
    ring
  intro k hk
  by_cases he : k = i
  · rw [he, g.temp_c]
  rw [same _ he hk]

lemma preheated (S : Script T p V) (t w : T.Row → ℝ)
    (ht : ∀ i, 0 ≤ t i) (hw : ∀ i, 0 < w i) :
    S.Reach (fun i => ⟨t i, S.X i, w i⟩) 1 0 := by
  let y (A : Finset T.Row) (i) : Tile p V :=
    if i ∈ A then ⟨t i, S.X i, w i⟩ else ⟨0, S.X i, t i + w i⟩
  suffices ∀ A, S.Reach (y A) 1 0 by simpa [y] using this Finset.univ
  intro A
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨fun i => t i + w i, ?_⟩
    simp only [y, Finset.notMem_empty, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]
    exact Play.refl ..
  | insert i A hi ih =>
    apply ih.heat i (t i)
    · simp only [y, hi, Finset.mem_insert_self, ↓reduceIte]
      exact ⟨(zero_add _).symm, rfl, ht i, S.rows.rail i, le_rfl, lt_add_of_pos_right _ (hw i)⟩
    intro k hk
    simp [y, hk]

lemma Reach.normal (h : S.Reach x M c) {i j : T.Row} {t δ d n : ℝ} {a : ℚ} (ne : i ≠ j)
    (g : Normal S.s t n (S.U i) (S.U j) (x i).L (x j).L (y i).L (y j).L a (S.I j + δ) d)
    (hn : 0 < n)
    (tie : (x i).t = (x j).t) (yi : (y i).t = (x i).t) (yj : (y j).t = (x j).t + t)
    (wi : (x i).w = t+n) (wj : (x j).w = t+n)
    (vi : (y i).w = n) (vj : (y j).w = n)
    (same : ∀ k, k ≠ i → k ≠ j → x k = y k) :
    S.Reach y (Matrix.transvection j i a * M) (c + (t * δ + S.s * d)) := by
  obtain ⟨fit, u, v, r, s, x1, x2, cmp, y1, y2⟩ := g
  let X k := {(x k) with L := if k=i then u else if k=j then v else (x k).L}
  let Y k := {(y k) with L := if k=i then r else if k=j then s else (y k).L}
  have hx : S.Reach X M c := by
    refine h.weaken fun k => ⟨rfl, le_rfl, ?_⟩
    simp only [X]
    split
    · subst k; rw [wi]; exact x1 _
    split
    · subst k; rw [wj]; exact x2 _
    · intros; rfl
  refine (hx.move (y := Y) ne ⟨tie, yi, yj, ?_, ?_, ?_, ?_, ?_⟩ ?_).weaken ?_
  all_goals try simp only [X, Y, wi, wj, vi, vj, min_self]
  · simpa [ne.symm] using cmp
  · exact fit
  · linarith
  · exact le_rfl
  · linarith
  · intro k hi hj; rw [same _ hi hj]; simp [hi, hj]
  · refine fun k => ⟨rfl, le_rfl, ?_⟩
    simp only
    split
    · subst k; rw [vi]; exact y1 _
    split
    · subst k; rw [vj]; exact y2 _
    · intros; rfl

end Script
end OAI.NumberTheory.Langlands.LatticeModifications.MeterTree
