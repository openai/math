module

public import OAI.NumberTheory.Langlands.BT.AptAPI
public import OAI.NumberTheory.Langlands.Rack.Side
public import OAI.Combinatorics.Langlands.GapSup

/-!
# Blur

Approximation in directed gap with an accurate charge to shift.
Also some lattice interpolation helpers.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crop

open Combinatorics.Langlands

open Rack

variable {X : Type*} [Lattice X] [Ranked X] [BT X]

structure Blur (p d : ℝ) (x y : X) : Prop where
  right : gap x (shift y d) ≤ p * d
  left : gap y (shift x d) ≤ p * d

namespace Blur

variable {p q d d' : ℝ} {x y z : X}

lemma symm (h : Blur p d x y) : Blur p d y x := ⟨h.left, h.right⟩

lemma ofGap (hd : 0 ≤ d) (h : gap x y ≤ p * d) (g : gap y x ≤ p * d) : Blur p d x y :=
  ⟨(gap_anti_right (le_shift _ hd) _).trans h, (gap_anti_right (le_shift _ hd) _).trans g⟩

lemma refl (p : ℝ) (x : X) : Blur p 0 x x := ofGap le_rfl (by simp) (by simp)

lemma widen (h : Blur p d x y) (hp : 0 ≤ p) (hd : d ≤ d') : Blur p d' x y :=
  ⟨(gap_shift_antitone _ _ hd).trans (h.right.trans (by gcongr)),
   (gap_shift_antitone _ _ hd).trans (h.left.trans (by gcongr))⟩

lemma mono (h : Blur p d x y) (hd : 0 ≤ d) (hp : p ≤ q) : Blur q d x y :=
  ⟨h.right.trans (by gcongr), h.left.trans (by gcongr)⟩

lemma move (h : Blur p d x y) (t : ℝ) : Blur p d (shift x t) (shift y t) := by
  constructor <;> rw [shift_shift, add_comm t d, ← shift_shift, gap_shift_shift]
  · exact h.right
  · exact h.left

private lemma half (h : Blur p d x y) (g : Blur p d' y z) :
    gap x (shift z (d+d')) ≤ p * (d+d') := by
  rw [mul_add]
  refine (gap_triangle x (shift y d) _).trans (add_le_add h.right ?_)
  rw [add_comm d d', ← shift_shift, gap_shift_shift]
  exact g.right

lemma trans (h : Blur p d x y) (g : Blur p d' y z) : Blur p (d+d') x z :=
  ⟨half h g, by rw [add_comm d d']; exact half g.symm h.symm⟩

lemma map {Y : Type*} [Lattice Y] [Ranked Y] [BT Y] (σ : X → Y)
    (g : ∀ x y, gap (σ x) (σ y) = gap x y)
    (e : ∀ x d, σ (shift x d) = shift (σ x) d)
    (h : Blur p d x y) : Blur p d (σ x) (σ y) := by
  constructor <;> rw [← e, g]
  · exact h.right
  · exact h.left

end Blur

lemma gap_raise {x y z : X} (h : x ≤ y) {t : ℝ} (ht : 0 ≤ t) :
    gap z y - gap z (shift y t) ≤ gap z x - gap z (shift x t) := by
  let z' := shift z (-t)
  have e : z ⊔ z' = z := sup_eq_left.mpr (shift_le z (neg_nonpos.mpr ht))
  have a (u : X) : gap z u - gap z (shift u t) = gap z (z' ⊔ u) := by
    rw [gap_shift_right, sub_eq_iff_eq_add, ← gap_chain, e]
  rw [a, a]
  exact gap_anti_right (sup_le_sup le_rfl h) _

omit [BT X] in
lemma gap_meet (x y z : X) : gap x (y ⊓ z) = gap x y + gap (x ⊓ y) z := by
  rw [gap,gap,gap,inf_assoc]; ring

omit [BT X] in
lemma gap_floor (x : X) {y z : X} (h : y ≤ z) : gap (x ⊔ y) z = gap x z := by
  rw [gap_chain, gap_eq_zero.mpr h, sup_eq_right.mpr h, add_zero]

variable [MetricSpace X] [BTMetric X] [BT.Flat X]

lemma gap_interp (x y z w : X) {t : ℝ} (h : t ∈ Set.Icc 0 1) :
    gap (interp x y t) (interp z w t) ≤ (1-t)*gap x z + t*gap y w := by
  have i := rk_mono (le_inf
    (BT.interp_mono (inf_le_left (a := x) (b := z)) (inf_le_left (a := y) (b := w)) t)
    (BT.interp_mono inf_le_right inf_le_right t))
  unfold gap
  rw [BT.rk_interp _ _ h.1 h.2] at i ⊢
  linarith

end OAI.NumberTheory.Langlands.LatticeModifications.Crop
