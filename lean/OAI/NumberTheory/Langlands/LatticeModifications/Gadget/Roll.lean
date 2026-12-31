module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Gap
public import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.SlabRect
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import OAI.NumberTheory.Langlands.AbelSbBasic
import Mathlib.Tactic.Linarith

/-!
# Replicating leading-term costs

The band top contains a whole tail starting at depth `s`, and shift by
`t` moves it deep enough to avoid overlap. A cost gain detected in this
band replicates under shifts by `t`, as many times as fit in the window.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gadget

open CategoryTheory.Langlands
open scoped Ac

variable {N : Ac} [Tensor N] {X Y Z : N}
variable {C : Ac} [Abel C] [Measured C] [TauDepth C] [SemTensor C] [ProfileTensor C]
variable (G : Gadget N C)

variable {s t u h : ℝ}

lemma shift_floor (hs : 0 ≤ s) (ht : 0 ≤ t) (X : N) :
    G.shift t (G.floor s X) = G.floor (s+t) X := by
  rw [← G.shift_top, ← G.shift_add hs ht, G.shift_top]

lemma back_shift (hs : 0 ≤ s) (hh : 0 ≤ h) (le : s+h ≤ G.W)
    {A : G.c.Cut X} (ha : G.Slim h A) :
    G.back s (G.shift s A) = A := by
  have k : G.back s (⊥ : G.c.Cut X) ≤ G.floor h X := by
    rw [← G.slab_bot hs hh le]
    exact le_sup_left
  rw [back, shift, Mor.pull_push, ← Mor.pull_bot]
  exact sup_eq_left.mpr (k.trans ha)

lemma cost_shift (hs : 0 ≤ s) (hh : 0 ≤ h) (le : s+h ≤ G.W)
    (A : G.c.Cut X) (f : Mor X Y) {B : G.c.Cut Y} (hb : G.Slim h B) :
    G.c.cost (G.shift s A) f (G.shift s B) = G.c.cost A f B := by
  rw [G.c.cost_gap, ← G.shift_map, G.c.cost_gap]
  calc
    _ = gap (G.c.map f A) (G.back s (G.shift s B)) := Mor.gap_gc ..
    _ = _ := by rw [G.back_shift hs hh le hb]

private lemma repeat_aux
    (hs : 0 ≤ s) (ht : 0 ≤ t)
    (A : G.c.Cut X) (f : Mor X Y)
    (C' : G.c.Cut Y) (hc : G.Slim s C')
    (n : ℕ) (le : s+n*t ≤ G.W) :
    n * (G.c.cost A f (G.shift t C') - G.c.cost A f C') ≤
      G.c.cost A f (G.shift (n*t) C') := by
  have hb : G.Slim (s+t) (G.shift t C') := by
    rw [Slim, ← G.shift_floor hs ht]; exact G.shift_mono _ hc
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact G.c.cost_nonneg ..
  | succ n ih =>
    rw [Nat.cast_succ, add_one_mul] at le
    have hu : 0 ≤ n*t := mul_nonneg (Nat.cast_nonneg _) ht
    have he := G.c.cost_difference_mono f (G.shift_le (n*t) A)
      (G.shift_mono (n*t) (G.shift_le t C'))
    rw [G.cost_shift hu (add_nonneg hs ht) (by linarith) _ _ hb,
      G.cost_shift hu hs (by linarith) _ _ hc] at he
    rw [Nat.cast_succ, add_one_mul, add_one_mul, add_comm _ t,
        G.shift_add ht hu]
    exact (add_le_add (ih (by linarith)) he).trans (by linarith)

/-- Replication estimate from a band to a slab. -/
lemma roll (hs : 0 ≤ s) (ht : 0 < t) (hh : s+t ≤ h) (hw : h ≤ G.W)
    (A : G.c.Cut X) (f : Mor X Y) (B B' : G.c.Cut Y)
    (hb : B ≤ B') (hc : G.Slim s B') (hn : G.shift t B' ≤ B) :
    (h-s-t) * (G.c.cost A f B - G.c.cost A f B') ≤
      t * G.c.cost A f (G.floor h Y) := by
  let n := ⌊(h-s)/t⌋₊
  have nn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have un : 0 ≤ n*t := mul_nonneg nn ht.le
  have hi : s+n*t ≤ h := by
    have : n*t ≤ h-s :=
      (le_div_iff₀ ht).mp (Nat.floor_le (div_nonneg (by linarith) ht.le))
    linarith only [this]
  have lo : h-s-t ≤ t*n := by
    have : h-s < (n+1)*t :=
      (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one _)
    linarith only [this]
  calc
    _ ≤ (t*n) * (G.c.cost A f B - G.c.cost A f B') :=
      mul_le_mul_of_nonneg_right lo (sub_nonneg.mpr (G.c.cost_mono f le_rfl hb))
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ ht.le
      calc
        _ ≤ n * (G.c.cost A f (G.shift t B') - G.c.cost A f B') :=
          mul_le_mul_of_nonneg_left (sub_le_sub (G.c.cost_mono f le_rfl hn) le_rfl) nn
        _ ≤ G.c.cost A f (G.shift (n*t) B') :=
          repeat_aux G hs ht.le A f B' hc n (hi.trans hw)
        _ ≤ _ := G.c.cost_mono f le_rfl (by
          apply (G.floor_anti hi Y).trans
          rw [← G.shift_floor hs un]
          exact G.shift_mono _ hc)

end OAI.NumberTheory.Langlands.LatticeModifications.Gadget
