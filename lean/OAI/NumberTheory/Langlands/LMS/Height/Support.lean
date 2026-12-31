module

public import OAI.NumberTheory.Langlands.LMS.LMSHeightDefs
import OAI.NumberTheory.Langlands.CAT0Basic
import Mathlib.Data.EReal.Inv

/-!
# Height support at a neutral point

The inequality follows from geodesic concavity and a quadratic majorant
with equality at the neutral point.
-/

public section

namespace OAI.NumberTheory.Langlands.LMS.Height

private theorem small {a b : ℝ}
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → a ≤ t * b) : a ≤ 0 := by
  by_contra! ha
  have hb := h 1 one_pos le_rfl
  rw [one_mul] at hb
  have hb' : 0 < b := ha.trans_le hb
  have le := h ((a/2) / b) (by positivity) ((div_le_one hb').mpr (by linarith))
  rw [div_mul_cancel₀ _ hb'.ne'] at le
  linarith

private theorem contact {X : Type*} [MetricSpace X] [Zero X] [CAT0 X]
    (g : X → EReal) {w : ℝ} (hw : 0 ≤ w) (y : X)
    (hg : EGeoConcave g)
    (upper : ∀ x, g x ≤ ↑(w * ((dist x 0 ^ 2 + dist y 0 ^ 2) / 2) : ℝ))
    (hy : ↑(w * dist y 0 ^ 2) ≤ g y)
    (x : X) :
    g x ≤ ↑(w * pairing x y) := by
  by_contra! h
  obtain ⟨r, hr, hx⟩ := EReal.exists_between_coe_real h
  suffices r - w * pairing x y ≤ 0 by
    exact (not_lt_of_ge (sub_nonpos.mp this)) (EReal.coe_lt_coe_iff.mp hr)
  refine small (b := w * dist y x ^ 2 / 2) ?_
  intro t ht ht'
  have le := EReal.coe_le_coe_iff.mp ((hg hy hx.le ht.le ht').trans (upper _))
  rw [← mul_le_mul_iff_right₀ ht, pairing, dist_comm x y]
  linarith only [le, mul_le_mul_of_nonneg_left (dist_interp_sq_le y x 0 ht.le ht') hw]

variable {C : Ac} [Tensor C] [Rows C] {I : Type*} {n : I → ℝ}
  {G : LMS C} {L : I → LMS C} {R : ∀ i, G.Solar (L i)}
  {H : Height G n L R} {A : Row C}

theorem support_aux
    (self : ∀ i (y : G A), (R i).J y (R i y) = dist y 0 ^ 2)
    (lip : ∀ i (x y : G A), (R i).J x (R i y) ≤ dist x 0 * dist y 0)
    (conc : ∀ s (z : ∀ i, L i A), EGeoConcave (H.adj s z))
    (hne : H.Neutral) (hn : ∀ i, 0 < n i) (s : Finset I)
    (x : G A) {y : G A} (hy : H.d y = 0) :
    ↑(∑ i ∈ s, n i * ((R i).J x (R i y) - pairing x y)) ≤ H.h x := by
  have hw : 0 ≤ ∑ i ∈ s, n i := Finset.sum_nonneg (fun i _ => (hn i).le)
  suffices bound : H.adj s (fun i => R i y) x ≤ ↑((∑ i ∈ s, n i) * pairing x y) by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h, ← EReal.neg_le_neg_iff,
      neg_neg, ← EReal.coe_neg, neg_sub, EReal.coe_sub]
    rw [EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))]
    exact bound
  refine contact _ hw y (conc ..) ?_ ?_ x
  · intro u
    refine (add_le_add (hne.nonpos u) le_rfl).trans ?_
    rw [zero_add, EReal.coe_le_coe_iff, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      ((lip i u y).trans (by linarith only [sq_nonneg (dist u 0 - dist y 0)])) (hn i).le
  · rw [adj, hy, zero_add, Finset.sum_mul]
    simp only [self, le_refl]

theorem neutral_split (hne : H.Neutral) {x : G A} (hx : G.Split x) : H.d x = 0 := by
  induction hx with
  | zero _ => exact H.d_zero _
  | shift _ _ ih => rw [H.d_shift, hne.top_zero, ih, mul_zero, EReal.coe_zero, add_zero]
  | act _ _ ih => rwa [H.d_act]
  | sum _ _ h ih ih' =>
    have nz := (EReal.coe_pos.mpr h.sum.dim_pos).ne'
    refine (mul_eq_zero.mp ?_).resolve_left nz
    rw [H.d_sum, ih, ih', mul_zero, mul_zero, add_zero]

theorem add_le_aux (conc : EGeoConcave (H.d (A := A))) (x y : G A) :
    H.d x + H.d y ≤ H.d (coneAdd x y) := by
  refine EReal.add_le_of_forall_lt fun _ hx _ hy => ?_
  obtain ⟨a, ha, hx⟩ := EReal.exists_between_coe_real hx
  obtain ⟨b, hb, hy⟩ := EReal.exists_between_coe_real hy
  refine (add_le_add ha.le hb.le).trans ?_
  rw [coneAdd, H.d_dilate _ (by norm_num)]
  rw [← EReal.coe_add, show a + b = 2 * ((1 - 1 / 2) * a + 1 / 2 * b) by ring, EReal.coe_mul]
  exact mul_le_mul_of_nonneg_left
    (conc hx.le hy.le (by norm_num) (by norm_num))
    (EReal.coe_pos.mpr (by norm_num)).le

end OAI.NumberTheory.Langlands.LMS.Height
