module

public import OAI.NumberTheory.RankCircuits.Torque.Prism.Teeth
public import OAI.NumberTheory.RankCircuits.Window.Heat.Clip

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Prism

open Window Pas

/-- Twin rank score; tooth discretized, adjustable sharpness. -/
def spoke {m : ℕ} (r : ℕ) (θ : ℝ) (i : Fin (2*m)) :=
  clip 1 ((1 - center m r i) / θ)

lemma spoke_abs {m : ℕ} (r θ) (i : Fin (2*m)) : |spoke r θ i| ≤ 1 :=
  (clip_le_left ..).trans (abs_one ..).le

lemma spoke_mono {m : ℕ} (r) {θ} (h : 0 ≤ θ) : Antitone (spoke (m := m) r θ) := by
  intro i j l
  unfold spoke
  rw [clip_eq_min_max zero_le_one, clip_eq_min_max zero_le_one]
  exact min_le_min le_rfl <| max_le_max le_rfl <|
    div_le_div_of_nonneg_right (sub_le_sub le_rfl (Teeth.center_mono _ _ l)) h

namespace Teeth

variable {m r : ℕ}

lemma spoke_one (h : Teeth m r) (i : Fin (2*m)) :
    spoke r 1 i = 1 - center m r i := by
  have p := h.center_le i.isLt
  norm_num at p
  rw [spoke, div_one]
  apply clip_of_abs_le
  rw [abs_le]; constructor <;> linarith [center_nonneg m r i]

lemma spoke_fst (h : Teeth m r) (i : Fin m) :
    2 * spoke r 1 (fstRow i) = 1 - jitter r i := by
  rw [h.spoke_one, val_fstRow, jitter]; ring

lemma spoke_snd (h : Teeth m r) (i : Fin m) :
    2 * spoke r 1 (sndRow i) = -1 - jitter r i := by
  rw [h.spoke_one, val_sndRow, h.center_add, jitter]; ring


lemma spoke_rev (h : Teeth m r) (θ) (i : Fin (2*m)) :
    spoke r θ i.rev = -spoke r θ i := by
  unfold spoke
  rw [← clip_neg, ← neg_div]
  have f := h.center_flip (i := i.rev) (j := i) (k := 2) (by rw [Fin.val_rev]; omega)
  rw [Nat.cast_ofNat] at f
  rw [show 1 - center m r i.rev = -(1-center m r i) from by linarith]

lemma spoke_sum (h : Teeth m r) (θ) : ∑ i : Fin (2*m), spoke r θ i = 0 := by
  have e := Equiv.sum_comp (Fin.revPerm (n := 2*m)) (spoke r θ)
  change ∑ i : Fin (2*m), spoke r θ i.rev = _ at e
  simp only [h.spoke_rev, Finset.sum_neg_distrib] at e
  linarith

lemma spoke_sub (h : Teeth m r) {θ} (p : 0 < θ) {i j : Fin (2*m)} {d : ℕ} (l : j.val ≤ i.val + d) :
    spoke r θ i - spoke r θ j ≤ (d / (m:ℝ) + 1 / (r:ℝ)) / θ := by
  by_cases ji : j ≤ i
  · exact (sub_nonpos.mpr (spoke_mono _ p.le ji)).trans (by positivity)
  unfold spoke
  apply ((le_abs_self _).trans (clip_sub_le ..)).trans
  rw [← sub_div, sub_sub_sub_cancel_left, abs_div, abs_of_pos p,
    abs_of_nonneg (sub_nonneg.mpr (center_mono m r (lt_of_not_ge ji).le))]
  apply div_le_div_of_nonneg_right _ p.le
  have : ((j:ℕ):ℝ)/m ≤ i.val/m + d/(m:ℝ) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast l) (by positivity)
  linear_combination this + (abs_le.mp (h.center_error i)).1 + (abs_le.mp (h.center_error j)).2

lemma spoke_away (h : Teeth m r) {θ} (p : 0 < θ) (i : Fin (2*m))
    (l : |((i:ℕ):ℝ)-m| ≥ (m:ℝ)*(θ + 1 / (r:ℝ))) :
    spoke r θ i = if i.val < m then 1 else -1 := by
  classical
  rw [spoke, clip_eq_min_max zero_le_one]
  have m0 : 0 < (m:ℝ) := by exact_mod_cast h.1
  have z : θ + 1 / r ≤ |((i:ℕ):ℝ)/m - 1| := by
    rw [div_sub_one m0.ne', abs_div, abs_of_pos m0, le_div_iff₀' m0]
    exact l
  have u := abs_le.mp (h.center_error i)
  have w : 0 ≤ 1 / (r:ℝ) := by positivity
  rw [div_right_comm] at u
  split
  next l =>
    rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_one m0).mpr (by exact_mod_cast l.le)))] at z
    apply min_eq_left
    suffices 1 ≤ (1-center m r i)/θ by exact this.trans (le_max_right ..)
    rw [le_div_iff₀ p]; linarith
  next l =>
    rw [abs_of_nonneg (sub_nonneg.mpr ((one_le_div m0).mpr
      (by exact_mod_cast (le_of_not_gt l))))] at z
    have : (1-center m r i)/θ ≤ -1 := by rw [div_le_iff₀ p]; linarith
    rw [max_eq_left this, min_eq_right (by norm_num : (-1:ℝ) ≤ 1)]


lemma spoke_gap (h : Teeth m r) {θ} (p : 0 < θ) :
    (∑ i : Fin (2*m), (spoke r θ i - if i.val < m then 1 else -1)^2) ≤
      16*m*(θ + 1 / (r:ℝ)) := by
  let d := (m:ℝ)*(θ+1/r)
  have d1 : 1 ≤ d := by
    unfold d
    have rr : 0 < (r:ℝ) := by exact_mod_cast h.pos
    rw [mul_add, ← mul_div_assoc, mul_one]
    exact le_add_of_nonneg_of_le (by positivity)
      ((one_le_div rr).mpr (by exact_mod_cast Nat.le_of_dvd h.1 h.2))
  let s : Finset (Fin (2*m)) := Finset.univ.filter fun i => |((i:ℕ):ℝ)-m| < d
  have card : (s.card : ℝ) ≤ 4*d := by
    let a := ⌈d⌉₊
    have da : d ≤ a := Nat.le_ceil _
    have sub : s.image Fin.val ⊆ Finset.Ico (m-a) (m+a) := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨lo,up⟩ := abs_lt.mp ((Finset.mem_filter.mp hj).2.trans_le da)
      rw [Finset.mem_Ico, Nat.sub_le_iff_le_add]
      constructor
      · exact_mod_cast show (m:ℝ) ≤ j.val + (a:ℝ) from by linarith
      · exact_mod_cast show (j.val:ℝ) < m + (a:ℝ) from by linarith
    have c := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at c
    have w : (s.card:ℝ) ≤ 2*(a:ℝ) := by exact_mod_cast show s.card ≤ 2*a by omega
    have ad : (a:ℝ) < d+1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  calc
    _ ≤ ∑ i : Fin (2*m), if |((i:ℕ):ℝ)-m| < d then 4 else (0:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs with x y y
      · have z := abs_le.mp (spoke_abs r θ i)
        nlinarith
      · rw [h.spoke_away p i (le_of_not_gt y), ite_eq_left x]; norm_num
      · have z := abs_le.mp (spoke_abs r θ i)
        nlinarith
      · rw [h.spoke_away p i (le_of_not_gt y), ite_eq_right x]; norm_num
    _ = s.card * 4 := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by unfold d at card; linear_combination 4*card

end Teeth

namespace Rail

variable {S : Type*} {m : ℕ} (R : Rail S m) {r : S → Route}

/-- Use the sorted index as a port (so it is uniformly distributed). -/
def routed (hr : R.strip.Free r) : Port S (Fin (2*m)) where
  get := R.pos r
  put s i := R.strip.put s ((r s).pos.symm i)
  get_put s i := by rw [R.pos_put hr, Equiv.apply_symm_apply]
  put_get s := by rw [pos, Equiv.symm_apply_apply, Port.put_get]
  put_put s i j := by rw [hr, Port.put_put]

lemma pos_chunk (s : S) : (R.pos r s).val < m ↔ R.bit.get s = (r s).first := by
  rw [pos, R.get_eq, Route.pos_apply]
  split
  · rename_i e; simp [e]
  · rename_i e; simp [e]

end Rail

end OAI.NumberTheory.RankCircuits.Prism
