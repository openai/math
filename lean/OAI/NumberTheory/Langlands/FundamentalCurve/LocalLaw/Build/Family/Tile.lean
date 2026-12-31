module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.LimitPay
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Bisection

/-!
# Ordinary quotes on a simplex
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open MeasureTheory Filter Set Topology

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
  {I : Type} [Fintype I]

namespace Family
variable (F : Family D)

/-- Relative volume. -/
def share (w : Vec I) (x : (F.box w).L) : ℝ :=
  rk x / (F.field w).vol

theorem share_nonneg (w : Vec I) (x) : 0 ≤ F.share w x :=
  div_nonneg (rk_nonneg _) (F.field w).pos.le

theorem share_le (w : Vec I) (x) : F.share w x ≤ 1 :=
  (div_le_one (F.field w).pos).mpr (rk_mono le_top)

theorem split_rk {u v w : Vec I} {i} (s : Split u v w i) (z : Vec I) (t) :
    rk ((F.cost w z).cut t) =
      rk ((F.cost u z).cut t) + rk ((F.cost v z).cut (t-z i*u i)) := by
  let E := F.initial s.left (show u i ≤ w i by linarith only [s.add,v.pos i])
  let R := F.erosion s.right (u i) (w i) (u.pos i).le le_rfl (by linarith only [s.add])
  have e := congrArg rk (F.lift_cut E z t)
  have r := congrArg rk (F.lift_cut R z t)
  rw [E.rk_lift,mul_zero,sub_zero,Box.axis_zero,rk_bot,sup_bot_eq] at e
  rw [R.rk_lift,Box.axis_width,inf_top_eq] at r
  linarith only [e,r,rk_sup_add_rk_inf ((F.cost w z).cut t) ((F.box w).axis i (u i))]

theorem share_half (z w : Vec I) (t i) :
    2*F.share w ((F.cost w z).cut t) =
      F.share _ ((F.cost (w.half i) z).cut t) +
      F.share _ ((F.cost (w.half i) z).cut (t-z i*w i/2)) := by
  have v := F.vol_div (w.half_agree i)
  rw [Vec.half_i,div_div_eq_mul_div,
    div_left_inj' (w.pos i).ne'] at v
  unfold share
  rw [F.split_rk (w.half_split i),Vec.half_i,← mul_div_assoc,← v,
    mul_div_assoc,← add_div]
  ring_nf

variable (z : Vec I) (l : List (Label D I)) (c : ℝ)

/-- Maximal deficit of the lower and upper parts. -/
def deficit (w : Vec I) (x : (F.box w).L) :=
  max (F.quote z l c * F.share w x - F.charge w z l c x ⊥)
      (F.quote z l c * (1-F.share w x) - F.charge w z l c ⊤ x)

theorem deficit_bd (w : Vec I) (x) : F.deficit z l c w x ≤ F.quote z l c :=
  max_le
    ((sub_le_self _ (F.charge_nonneg ..)).trans
      (mul_le_of_le_one_right (F.quote_nonneg ..) (F.share_le ..)))
    ((sub_le_self _ (F.charge_nonneg ..)).trans
      (mul_le_of_le_one_right (F.quote_nonneg ..) (sub_le_self _ (F.share_nonneg ..))))

theorem deficit_abs (w : Vec I) (x) :
    |F.quote z l c * F.share w x - F.charge w z l c x ⊥| ≤ F.deficit z l c w x :=
  abs_le'.mpr ⟨le_max_left .., le_max_of_le_right (by
    linarith only [F.charge_pair w z l c x,F.pay_le z l c w])⟩

theorem piece_half (w : Vec I) (i) {x y} (hx : UpperEvent x) (hy : UpperEvent y) :
    F.piece (w.half i) z l c x y +
      F.piece (w.half i) z l c (erode x i (w i/2)) (erode y i (w i/2)) ≤
      2*F.piece w z l c x y := by
  have h := F.piece_split w z l c (w.half_split i) hx hy
  rw [Vec.half_i] at h
  apply (mul_le_mul_iff_left₀ (w.pos i)).mp
  linarith

private theorem numeric {a b x y a' b' x' y' A B X Y : ℝ}
    (ha : 2*A = a+a') (hb : 2*B = b+b')
    (hx : x+x' ≤ 2*X) (hy : y+y' ≤ 2*Y) :
    2*max (A-X) (B-Y) ≤ max (a-x) (b-y) + max (a'-x') (b'-y') := by
  rcases max_choice (A-X) (B-Y) with e|e
  · rw [e]
    exact (show _ ≤ (a-x)+(a'-x') by linarith).trans
      (add_le_add (le_max_left ..) (le_max_left ..))
  · rw [e]
    exact (show _ ≤ (b-y)+(b'-y') by linarith).trans
      (add_le_add (le_max_right ..) (le_max_right ..))

theorem deficit_step (r w : Vec I) (t i) :
    2*F.deficit z l c w ((F.cost w r).cut t) ≤
      F.deficit z l c _ ((F.cost (w.half i) r).cut t) +
      F.deficit z l c _ ((F.cost (w.half i) r).cut (t-r i*w i/2)) := by
  have v := congrArg (F.quote z l c * ·) (F.share_half r w t i)
  apply numeric
  · linarith only [v]
  · linarith only [v]
  · have h := F.piece_half z l c w i (r.upper t) .empty
    rw [erode_sub,← mul_div_assoc] at h
    simpa [piece,erode,F.cut] using h
  · have h := F.piece_half z l c w i .univ (r.upper t)
    rw [erode_sub,← mul_div_assoc] at h
    simpa [piece,erode,F.cut] using h

theorem cost_bot (w : Vec I) {t} (ht : t < 0) : (F.cost w z).cut t = ⊥ := by
  rw [F.cut,← (F.box w).cube.cut_empty]
  refine ((cut_le _ (z.upper _) .empty ?_)).antisymm (by simp)
  filter_upwards [(F.box w).ae_mem] with x hx
  change -t ≤ z.linear x → False
  exact fun h => (not_lt_of_ge (h.trans (z.range hx).2)) (neg_pos.mpr ht)

theorem cost_top (w : Vec I) {t} (ht : z.linear w.val ≤ t) : (F.cost w z).cut t = ⊤ := by
  rw [F.cut,← (F.box w).cube.cut_univ]
  refine le_antisymm (by simp) (cut_le _ .univ (z.upper _) ?_)
  exact (F.box w).ae_mem.mono fun _ hx _ => (neg_le_neg ht).trans (z.range hx).1

theorem deficit_uniform (r : Vec I) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ w in atTop, ∀ t, F.deficit z l c w ((F.cost w r).cut t) ≤ ε := by
  apply Bisection.uniform (F.deficit_step z l c r)
    (fun _ _ => F.deficit_bd ..) _ ε hε
  intro δ hδ
  filter_upwards [(F.tendsto_pay z l c).eventually
    (le_mem_nhds (sub_lt_self _ hδ))] with w hw
  have k : F.quote z l c - F.pay w z l c ≤ δ := sub_le_comm.mp hw
  rintro t (h|h)
  · rw [F.cost_bot _ _ h, deficit, F.charge_full, share, rk_bot, zero_div, mul_zero,
      sub_zero,mul_one]
    exact max_le ((sub_le_self _ (F.charge_nonneg ..)).trans hδ.le) k
  · rw [F.cost_top _ _ h, deficit,F.charge_full,
      show F.share w ⊤ = 1 from div_self (F.field w).pos.ne', mul_one,sub_self,mul_zero]
    exact max_le k ((sub_le_self _ (F.charge_nonneg ..)).trans hδ.le)

end Family
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
