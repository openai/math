module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Charges
public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Spill

/-! Averaging spill and telescoping the reserve. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer

open CategoryTheory.Langlands
open scoped Ac Classical BigOperators

private lemma scale_spill {a b c w S P X D Y Z R A B E : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : c = a*b) (hw : 0 < w)
    (h : a*S * Y + b*P * (X - D) ≤ Z - R +
      w * (max A (a*S) * max B (b*P)) + (A + a*S) * E) :
    S * (Y/(b*w)) + P * (X/(a*w) - D/(a*w)) ≤ Z/(c*w) - R/(c*w) +
      max (A/a) S * max (B/b) P + (A/a + S) * (E/(b*w)) := by
  subst c
  have eA : max (A/a) S = max A (a*S) / a := by
    rw [← max_div_div_right ha.le]
    field_simp
  have eB : max (B/b) P = max B (b*P) / b := by
    rw [← max_div_div_right hb.le]
    field_simp
  rw [eA, eB]
  generalize max A (a*S) = A', max B (b*P) = B' at h ⊢
  field_simp
  linarith only [h]

variable {C : Ac} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C]
  {L κ α : Type} {b : Tempo}
  {x : Reed C L} {y z : Bow C L κ}

private lemma push_prev [Fintype α]
    (hx : x.Valid b.H) (hy : y.Valid b.H)
    (f : Mor z.obj (x.obj ⋆ₒ y.obj))
    (hf : ∀ l s, f.push (z.tag l s) = diamond b.H (x.tag l) (y.tag l s))
    (c : Cells κ α) (l a) :
    f.push (z.prev c l a) = diamond b.H (x.tag l) (y.prev c l a) := by
  unfold Bow.prev
  generalize pred c.w a = s
  induction s using Finset.induction with
  | empty => rw [Finset.sup_empty, Mor.push_bot, Finset.sup_empty, diamond_bot_right]
  | insert i s _ ih =>
    have hk := killed_cut_mono (hy.killed l 0)
      (show s.sup (y.call c l) ≤ _ from Finset.sup_le fun _ _ ↦ hy.call_le c l _)
    rw [Finset.sup_insert, Finset.sup_insert, Mor.push_sup, ih,
      Bow.call, hf, ← diamond_sup_right (hx.killed _) (hy.killed ..) hk]
    rfl

variable [Fintype L]
private lemma reserve_tel (r : Finset L → ℝ) (he : r ∅ = 0) (hu : 0 ≤ r Finset.univ)
    {d : ℝ} (hd : 0 ≤ d) :
    0 ≤ 𝔼 l, (r (insert l (pred 0 l)) - r (pred 0 l)) / d := by
  rw [← Finset.expect_div, Finset.expect_eq_sum_div_card, sum_tel 0 (initial_univ _), he, sub_zero]
  positivity

public theorem mean_spill [Subsingleton (Eval C)] [Fintype α]
    (hb : b.Valid) (hx : x.Valid b.H) (hy : y.Valid b.H) (hz : z.Valid b.H)
    (hu : z.unit = x.unit * y.unit)
    (f : Mor z.obj (x.obj ⋆ₒ y.obj)) (hr : f.staram.rel x.cost y.cost z.cost)
    (hf : ∀ l s, f.push (z.tag l s) = diamond b.H (x.tag l) (y.tag l s))
    (c : Cells κ α) (a : α)
    {S P M : ℝ} (hS : 0 ≤ S) (hP : 0 ≤ P) (hM : ∀ l, x.rate l ≤ M) :
    S * y.second c b.w b.x a + P * (x.usable b.w b.y - x.usable b.w (b.y+b.w)) ≤
      z.third c b.w a + (𝔼 l, max (x.rate l) S * max (y.rate c a l) P) +
      (M + S) * y.refrain.loose b.w (b.x+b.w) := by
  let r (s : Finset L) := gap (show Sb z.obj from z.refrain.shelf 0 s)
    (baseline f (x.shelf b.y s) y.cost)
  have he : r ∅ = 0 := by
    simp only [r, Reed.shelf, Finset.sup_empty, sup_bot_eq]
    exact gap_eq_zero.mpr hr
  have hm := reserve_tel r he (gap_nonneg ..) (mul_pos hz.unit hb.w).le
  refine le_trans ?_ (add_le_add (add_le_add (sub_le_self _ hm) le_rfl) le_rfl)
  rw [Bow.second, Reed.usable_eq, Reed.usable_eq, ← Finset.expect_sub_distrib,
    Finset.mul_expect, Finset.mul_expect, ← Finset.expect_add_distrib,
    Bow.third, ← Finset.expect_sub_distrib, ← Finset.expect_add_distrib,
    Reed.loose, Finset.mul_expect, ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun l _ ↦ ?_
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (add_le_add (hM l) le_rfl)
    (div_nonneg (gap_nonneg ..) (mul_pos hy.unit hb.w).le)))
  apply scale_spill hx.unit hy.unit hu hb.w
  have hd := gap_anti_right (x.prior_add hb.y hb.w.le l)
    (tail (b.y+b.w) (x.tag l))
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sub_le_sub le_rfl hd) (mul_nonneg hy.unit.le hP))) ?_
  simp only [r, Reed.shelf_insert, tail_zero]
  exact spill f hb (hx.killed l) (hy.killed l 0)
    (hy.call_le c l a) (hy.prev_le c l a) (y.posts_le c l a)
    (hz.call_le c l a) (hz.prev_le c l a)
    (hf ..) (push_prev hx hy f hf c l a) (hf ..)
    (x.prior b.y l) y.cost (z.base l)
    (mul_nonneg hx.unit.le hS) _

end OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer
