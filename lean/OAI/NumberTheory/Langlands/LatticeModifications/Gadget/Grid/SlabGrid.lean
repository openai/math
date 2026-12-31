module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.SlabBasic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# A grid of slabs

An early offset (fraction `a` through) gets a good slab. Namely whenever every
slab has rate at most `r` and total deficit is at most `a*b` per unit width, at
this offset the slab already has rate at least `r-b`. Used directly for a
near-full trim. But also used in substantially less than full rank, for a
complex with a cut boundary condition.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gadget

open CategoryTheory.Langlands
open scoped Ac

variable {N : Ac} [Tensor N] {X Y Z : N}
variable {C : Ac} [Abel C] [Measured C] [TauDepth C] [SemTensor C] [ProfileTensor C]
variable (G : Gadget N C)
open Finset

structure Grid (n : ℕ) (h : ℝ) : Prop where
  pos : 0 < h
  eq : G.W = n*h

namespace Grid

variable {G} {n : ℕ} {h : ℝ} (g : G.Grid n h)
include g

lemma count : 1 ≤ n := by
  by_contra! hn
  have := G.pos
  rw [g.eq, Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hn), Nat.cast_zero, zero_mul] at this
  exact (lt_irrefl _ this)

lemma bound : h ≤ G.W := by
  rw [g.eq]
  exact le_mul_of_one_le_left g.pos.le (Nat.one_le_cast.mpr g.count)

lemma lower (i : ℕ) : 0 ≤ i*h := mul_nonneg (Nat.cast_nonneg _) g.pos.le

lemma upper {i : ℕ} (hi : i < n) : i*h + h ≤ G.W := by
  rw [g.eq, ← add_one_mul]
  apply mul_le_mul_of_nonneg_right _ g.pos.le
  exact_mod_cast Nat.succ_le_of_lt hi

lemma sum_shift {s : ℝ} (hs : 0 ≤ s) (A : G.c.Cut X) :
    ∑ i ∈ range n, G.thin h (G.slab h (s + i*h) A) = G.c.size (G.back s A) := by
  let f (i : ℕ) := G.c.size (G.back (s + i*h) A)
  have diff (i : ℕ) :
      G.thin h (G.slab h (s + i*h) A) = (f i - f (i+1)) + h*G.rank X := by
    rw [G.thin_slab g.pos.le g.bound (add_nonneg hs (g.lower i))]
    dsimp [f]
    rw [Nat.cast_add, Nat.cast_one, add_one_mul, add_assoc]
  simp_rw [diff]
  rw [sum_add_distrib, sum_range_sub', sum_const, card_range, nsmul_eq_mul]
  unfold f
  rw [Nat.cast_zero, zero_mul, add_zero, ← mul_assoc, ← g.eq,
    G.back_add hs G.pos.le, G.back_full, G.c.size_top, sub_add_cancel]

lemma sum (A : G.c.Cut X) :
    ∑ i ∈ range n, G.thin h (G.slab h (i*h) A) = G.c.size A := by
  simpa only [zero_add, G.back_zero] using g.sum_shift le_rfl A

variable {a b : ℝ}

@[expose] noncomputable
def atTime (_ : G.Grid n h) (a : ℝ) : ℝ := (⌊a*n⌋₊ : ℝ) * h

lemma atTime_nonneg (a : ℝ) : 0 ≤ g.atTime a := g.lower _

lemma atTime_le (ha : 0 ≤ a) : g.atTime a ≤ a * G.W := by
  rw [g.eq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg ha (Nat.cast_nonneg _))) g.pos.le

private lemma floor_lt (ha : 0 ≤ a) (ha' : a < 1) : ⌊a*n⌋₊ < n :=
  (Nat.floor_lt (mul_nonneg ha (Nat.cast_nonneg _))).mpr <|
    mul_lt_of_lt_one_left (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one g.count)) ha'

lemma atTime_add (ha : 0 ≤ a) (ha' : a < 1) :
    g.atTime a + h ≤ G.W := g.upper (g.floor_lt ha ha')

lemma deficit (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 ≤ b)
    (A : G.c.Cut X) (r : ℝ)
    (hi : ∀ s, 0 ≤ s → s + h ≤ G.W → G.thin h (G.slab h s A) ≤ h*r)
    (lo : G.W*r - G.c.size A ≤ G.W*(a*b)) :
    h*r - G.thin h (G.slab h (g.atTime a) A) ≤ h*b := by
  let d (i : ℕ) := h*r - G.thin h (G.slab h (i*h) A)
  have hn (i : ℕ) (hi' : i ∈ range n) : 0 ≤ d i :=
    sub_nonneg.mpr (hi _ (g.lower _) (g.upper (mem_range.mp hi')))
  have total : ∑ i ∈ range n, d i = G.W*r - G.c.size A := by
    unfold d
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, g.sum,
      ← mul_assoc, ← g.eq]
  let k := ⌊a*n⌋₊
  have each (i : ℕ) (hi : i ∈ range (k+1)) : d k ≤ d i :=
    sub_le_sub le_rfl <| G.thin_mono h (G.slab_mono_time h (g.lower i)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hi)))
        g.pos.le) A)
  apply le_of_mul_le_mul_left _ (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) zero_lt_one)
  calc
    _ = ∑ _i ∈ range (k+1), d k := by
      simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; rfl
    _ ≤ ∑ i ∈ range (k+1), d i := sum_le_sum each
    _ ≤ ∑ i ∈ range n, d i := sum_le_sum_of_subset_of_nonneg
      (range_mono (g.floor_lt ha ha')) (fun i hi _ => hn i hi)
    _ = _ := total
    _ ≤ G.W*(a*b) := lo
    _ = (a*n)*(h*b) := by rw [g.eq]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one _).le (mul_nonneg g.pos.le hb)

lemma deficit_top (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 ≤ b)
    (A : G.c.Cut X)
    (lo : G.c.size (⊤ : G.c.Cut X) - G.c.size A ≤ G.W*(a*b)) :
    G.c.size (⊤ : G.c.Cut X) - G.c.size (G.slab h (g.atTime a) A) ≤ h*b := by
  rw [G.c.size_top] at lo
  have d := g.deficit ha ha' hb A (G.rank X)
    (fun _ _ _ => G.thin_le g.pos.le g.bound _) lo
  rw [← G.thin_top g.pos.le g.bound] at d
  simpa only [thin, sub_sub_sub_cancel_right] using d

end Grid
end OAI.NumberTheory.Langlands.LatticeModifications.Gadget
