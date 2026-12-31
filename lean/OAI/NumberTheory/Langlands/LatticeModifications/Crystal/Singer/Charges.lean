module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Cells
public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Trill
public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Step
public import Mathlib.Algebra.Order.BigOperators.Expect

/-! Raw charges at the stickers. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer
open scoped Classical BigOperators

private lemma scale {d w x y z : ℝ} (hd : 0 < d) (hw : 0 < w)
    (h : x ≤ w * y + z) :
    x / (d*w) ≤ y / d + z / (d*w) := by
  apply (div_le_div_of_nonneg_right h (mul_pos hd hw).le).trans
  rw [add_div]
  exact le_of_eq (by field_simp)

variable {C : Ac} [Abel C] [TauDepth C] {L κ α : Type}

namespace Reed

variable (r : Reed C L)

def shelf (t : ℝ) (s : Finset L) :=
  r.cost ⊔ s.sup fun l ↦ tail t (r.tag l)

lemma shelf_insert (t s l) :
    r.shelf t (insert l s) = r.shelf t s ⊔ tail t (r.tag l) := by
  rw [shelf, Finset.sup_insert, shelf, sup_assoc, sup_comm (tail ..)]

variable [Fintype L]

def prior (t : ℝ) (l : L) := r.shelf t (pred 0 l)

lemma prior_add {t w} (ht : 0 ≤ t) (hw : 0 ≤ w) (l) :
    r.prior (t+w) l ≤ r.prior t l :=
  sup_le_sup le_rfl (Finset.sup_mono_fun fun _ _ ↦ by rw [tail_add ht hw]; exact tail_le ..)

variable [Measured C]

def tick (t) (l) := gap (tail t (r.tag l)) (r.prior t l)

def rate (l) := crown (r.tag l) / r.unit

lemma usable_eq (w t) :
    r.usable w t = 𝔼 l, r.tick t l / (r.unit * w) := by
  rw [usable, ← step_total 0, ← Finset.expect_div, Finset.expect_eq_sum_div_card,
    Finset.card_univ, div_div]; rfl

variable {r} {w H : ℝ}

lemma Valid.usable_nonneg (hr : r.Valid H) (hw : 0 < w) (t) : 0 ≤ r.usable w t :=
  div_nonneg (gap_nonneg ..) (mul_nonneg (by positivity) (mul_pos hr.unit hw).le)

lemma Valid.loose_nonneg (hr : r.Valid H) (hw : 0 < w) (t) : 0 ≤ r.loose w t :=
  Finset.expect_nonneg fun _ _ ↦ div_nonneg (gap_nonneg ..) (mul_pos hr.unit hw).le

lemma Valid.usable_cap [(len C).DepthBounded] (hr : r.Valid H) (hw : 0 < w) {t} (ht : 0 ≤ t) :
    r.usable w t ≤ (𝔼 l, r.rate l) + r.usable w (t+w) := by
  rw [usable_eq, usable_eq, ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun l _ ↦ scale hr.unit hw ?_
  exact (gap_cap _ _ ht hw.le).trans
    (add_le_add le_rfl (gap_anti_right (r.prior_add ht hw.le l) _))

end Reed

namespace Bow
variable (r : Bow C L κ) (c : Cells κ α)

def call (l : L) (a : α) := r.tag l (c.s a)

def prev [Fintype α] (l : L) (a : α) :=
  (pred c.w a).sup (r.call c l)

variable {H : ℝ} {r}

lemma Valid.refrain (hr : r.Valid H) : r.refrain.Valid H :=
  ⟨hr.unit, fun l ↦ hr.killed l 0⟩

lemma Valid.call_le (hr : r.Valid H) (l a) : r.call c l a ≤ r.tag l 0 :=
  hr.anti l (c.s_nonneg _)

lemma Valid.prev_le [Fintype α] (hr : r.Valid H) (l a) : r.prev c l a ≤ r.tag l 0 :=
  Finset.sup_le fun _ _ ↦ hr.call_le c _ _

omit [TauDepth C] in
lemma posts_le [Fintype α] (r : Bow C L κ) (l a) :
    (c.box a).posts (r.tag l) ≤ r.prev c l a := by
  refine Finset.sup_le fun k hk ↦ ?_
  obtain ⟨b, hw, hb⟩ := c.across a k hk
  rw [← hb]
  exact Finset.le_sup (f := r.call c l) (mem_pred_of_lt hw)

lemma Valid.total [Fintype α] (hr : r.Valid H) (l) :
    Finset.univ.sup (r.call c l) = r.tag l 0 := by
  apply le_antisymm (Finset.sup_le fun _ _ ↦ hr.call_le c _ _)
  obtain ⟨a, ha⟩ := c.last
  rw [← ha]
  exact Finset.le_sup (f := r.call c l) (Finset.mem_univ a)

variable [Measured C] (r)

def rate (a : α) (l : L) :=
  (c.box a).cap (r.tag l) / r.unit

variable [Fintype L] [Fintype α]

/-- Slow-side cell charge. -/
def second (w t : ℝ) (a : α) :=
  𝔼 l, charge r.cost (r.call c l a) (r.prev c l a) t / (r.unit * w)

def base (l : L) : Sb r.obj := r.refrain.prior 0 l

/-- Whole-side cell charge. -/
def third (w : ℝ) (a : α) :=
  𝔼 l, step c.w (r.base l) (r.call c l) a / (r.unit * w)

lemma second_eq [Fintype κ] (w t a) :
    r.second c w t a = 𝔼 l, r.solo w t (c.before a) (c.s a) l := by
  refine Finset.expect_congr rfl fun l _ ↦ ?_
  rw [charge, prev, tail_finset_sup, solo, Cells.before, Finset.sup_image]
  rfl

variable {r} {w : ℝ}

lemma Valid.second_nonneg (hr : r.Valid H) (hw : 0 < w) (t a) :
    0 ≤ r.second c w t a :=
  Finset.expect_nonneg fun _ _ ↦ div_nonneg (gap_nonneg ..) (mul_pos hr.unit hw).le

lemma Valid.third_nonneg (hr : r.Valid H) (hw : 0 < w) (a) :
    0 ≤ r.third c w a :=
  Finset.expect_nonneg fun _ _ ↦ div_nonneg (gap_nonneg ..) (mul_pos hr.unit hw).le

lemma Valid.third_total (hr : r.Valid H) (w) :
    ∑ a, r.third c w a = r.refrain.usable w 0 := by
  unfold third
  rw [← Finset.expect_sum_comm, Reed.usable_eq]
  refine Finset.expect_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_div, step_total, hr.total, Reed.tick, tail_zero]
  rfl

variable [(len C).DepthBounded]

lemma Valid.second_cap (hr : r.Valid H) (hw : 0 < w) {t} (ht : 0 ≤ t) (a) :
    r.second c w t a ≤ (𝔼 l, r.rate c a l) + r.refrain.loose w (t+w) := by
  rw [Reed.loose, ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun l _ ↦ scale hr.unit hw ?_
  exact (charge_cap _ _ _ (r.posts_le c l a) ht hw.le).trans
    (add_le_add le_rfl (gap_mono_left (tail_mono _ (hr.call_le c l a)) _))

lemma Valid.third_cap (hr : r.Valid H) (hw : 0 < w) (a) :
    r.third c w a ≤ (𝔼 l, r.rate c a l) + r.refrain.usable w w := by
  rw [Reed.usable_eq, ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun l _ ↦ scale hr.unit hw ?_
  have h := charge_cap (r.base l) (r.call c l a) _ (r.posts_le c l a) le_rfl hw.le
  rw [charge, tail_zero, tail_zero, zero_add] at h
  refine h.trans (add_le_add le_rfl ((gap_mono_left
    (tail_mono _ (hr.call_le c l a)) _).trans (gap_anti_right ?_ _)))
  simpa only [zero_add] using! (r.refrain.prior_add (le_refl 0) hw.le l)

end Bow
end OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer
