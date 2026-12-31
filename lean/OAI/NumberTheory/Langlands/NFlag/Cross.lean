module

public import OAI.NumberTheory.Langlands.NFlag.Distance

/-!
# Mixed differences and a cubic-weight estimate

Used instead of the manuscripts' interpolation of parity to go from
second moment displacement to first moment. Consider two close pairs
of flags, (F,F') and (G,G'), each close up to score error t. Mixed
differences of their intersections at levels (i,j) are bounded by twice
the rectangle of (F,G)-cells within t of (i,j). This gives a bound in
terms of the **first** moment after inserting weights growing as
(|i-j| - 2t)₊. These weights probe the far-from-diagonal part of the
ordinary quadratic displacement. They gain us an extra power of
displacement in controlling its tail.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.NFlag
open Finset

private def mask (r : ℝ) (i k : ℕ) : ℝ :=
  if |(i : ℝ) - k| ≤ r then 1 else 0

private theorem mask_nonneg (r : ℝ) (i k : ℕ) : 0 ≤ mask r i k := by
  unfold mask
  split <;> norm_num

private theorem mask_sum (s : Finset ℕ) {r : ℝ} (hr : 1 ≤ r) (k : ℕ) :
    ∑ i ∈ s, mask r i k ≤ 3 * r := by
  unfold mask
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  let t := s.filter fun i : ℕ => |(i : ℝ) - k| ≤ r
  change (t.card : ℝ) ≤ _
  rcases t.eq_empty_or_nonempty with h|h
  · simp [h]; linarith
  let a := t.min' h
  let b := t.max' h
  have ha : a ∈ t := min'_mem _ _
  have hb : b ∈ t := max'_mem _ _
  have hh := card_le_card (show t ⊆ Icc a b from fun x hx =>
    mem_Icc.mpr ⟨min'_le _ _ hx, le_max' _ _ hx⟩)
  have hab : a ≤ b := le_max' _ _ ha
  rw [Nat.card_Icc] at hh
  have hv : (t.card : ℝ) + a ≤ b + (1:ℝ) := by exact_mod_cast (show t.card + a ≤ b+1 by omega)
  linarith [(abs_le.mp (mem_filter.mp ha).2).1, (abs_le.mp (mem_filter.mp hb).2).2]

variable {L : Type*} [Lattice L] [BoundedOrder L] [Ranked L]
  {n : ℕ} (F G F' G' : NFlag n L)

def crossWeight (t i j : ℕ) : ℝ :=
  max (|(i : ℝ) - j| - 2 * t) 0

def deficit (i j : ℕ) : ℝ :=
  mass (F.ge (i+1) ⊓ F.ge (j+1)) - mass (F.ge (i+1) ⊓ G.ge (j+1))

/-- Weighted crossing statistic (used principally for flags of equal
mass profile). -/
def cross (t : ℕ) : ℝ :=
  ∑ j ∈ range n, ∑ i ∈ range n, crossWeight t i j * deficit F G i j

@[simp] theorem cross_self (t) : F.cross F t = 0 := by simp [cross, deficit]

private theorem deficit_le (i j) :
    F.deficit G i j ≤ rdist (F.ge (j+1)) (G.ge (j+1)) := by
  let x := F.ge (i+1)
  let y := F.ge (j+1)
  let z := G.ge (j+1)
  change mass (x ⊓ y) - mass (x ⊓ z) ≤ rdist y z
  rw [mass, mass, sub_sub_sub_cancel_right]
  refine (le_abs_self _).trans ((abs_rk_sub_le_rdist _ _).trans ?_)
  have h := rdist_sup_add_rdist_inf x y x z
  rw [rdist_self, zero_add] at h
  exact (le_add_of_nonneg_left (rdist_nonneg ..)).trans h

private theorem deficit_nonneg (h : ∀ i, mass (F.ge i) = mass (G.ge i)) (i j) :
    0 ≤ F.deficit G i j := by
  apply sub_nonneg.mpr
  rcases le_total (j+1) (i+1) with hj | hi
  · rw [inf_eq_left.mpr (F.anti hj)]
    exact mass_mono inf_le_left
  · rw [inf_eq_right.mpr (F.anti hi), h]
    exact mass_mono inf_le_right

/-- Recover second-moment displacement from the weighted crossing
statistic plus a near-diagonal error. -/
theorem cost_le_cross (h : ∀ i, mass (F.ge i) = mass (G.ge i))
    (t : ℕ) {r : ℝ} (hr : 1 ≤ r) (ht : (t : ℝ) ≤ r) :
    r * F.cost G ≤ 2 * F.cross G t + 18 * r^2 * F.d1 G := by
  have rp : 0 < r := by linarith
  have he : G.energy = F.energy := by simp [energy_eq, h]
  have hc : F.cost G = 2 * ∑ j ∈ range n, ∑ i ∈ range n, F.deficit G i j := by
    rw [cost, he]
    simp only [energy, dot, slice, deficit, sum_sub_distrib]
    ring
  suffices r * ∑ j ∈ range n, ∑ i ∈ range n, F.deficit G i j ≤
      F.cross G t + 9 * r^2 * F.d1 G by rw [hc]; linarith only [this]
  rw [cross, d1, mul_sum, mul_sum (a := 9 * r^2), ← sum_add_distrib]
  apply sum_le_sum
  intro j _
  let d := rdist (F.ge (j+1)) (G.ge (j+1))
  have hd : 0 ≤ d := rdist_nonneg ..
  have hm : (∑ i ∈ range n, mask (3*r) i j * (r * d)) ≤ 9 * r^2 * d := by
    rw [← sum_mul, show 9 * r^2 * d = 3 * (3*r) * (r * d) by ring]
    exact mul_le_mul_of_nonneg_right (mask_sum _ (by linarith) _) (by positivity)
  refine le_trans ?_ (add_le_add le_rfl hm)
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have h0 := deficit_nonneg F G h i j
  unfold mask crossWeight
  split
  · rw [one_mul]
    exact le_add_of_nonneg_of_le (mul_nonneg (le_max_right ..) h0)
      (mul_le_mul_of_nonneg_left (deficit_le ..) rp.le)
  · rw [zero_mul, add_zero]
    exact mul_le_mul_of_nonneg_right (le_max_of_le_left (by linarith)) h0

/-- Distance in max score at most t. -/
def Close (t : ℕ) : Prop :=
  (∀ i, F.ge (i+t) ≤ G.ge i) ∧ (∀ i, G.ge (i+t) ≤ F.ge i)

private def rect (a b x y : L) : ℝ :=
  (mass (a ⊓ x) - mass (b ⊓ x)) - (mass (a ⊓ y) - mass (b ⊓ y))

private theorem subrect {a b x y u v : L} (hb : b ≤ u) (ha : u ≤ a)
    (hy : y ≤ v) (hx : v ≤ x) :
    0 ≤ rect u b v y ∧ rect u b v y ≤ rect a b x y := by
  refine ⟨sub_nonneg.mpr (mass_inc_inf_mono hb hy), ?_⟩
  unfold rect
  linarith only [mass_inc_inf_mono ha hy, mass_inc_inf_mono (hb.trans ha) hx]

private theorem rectangle {a b x y u v u' v' : L}
    (h : b ≤ u) (k : u ≤ a) (l : y ≤ v) (p : v ≤ x)
    (h' : b ≤ u') (k' : u' ≤ a) (l' : y ≤ v') (p' : v' ≤ x) :
    rect u u' v v' ≤ 2 * rect a b x y := by
  have he : rect u u' v v' = rect u b v y + rect u' b v' y
      - (rect u b v' y + rect u' b v y) := by unfold rect; ring
  linarith only [he, (subrect h k l p).2, (subrect h' k' l' p').2,
    (subrect h k l' p').1, (subrect h' k' l p).1]

theorem eval_rect {a b x y : ℕ} (h : a ≤ b) (h' : x ≤ y) :
    F.eval G (fun k l => if (a ≤ k ∧ k < b) ∧ (x ≤ l ∧ l < y) then 1 else 0) =
      (mass (F.ge a ⊓ G.ge x) - mass (F.ge b ⊓ G.ge x)) -
        (mass (F.ge a ⊓ G.ge y) - mass (F.ge b ⊓ G.ge y)) := by
  simp only [← eval_tail, ← eval_sub]
  apply eval_congr
  intro k _ l _ _
  split_ifs <;> first | omega | norm_num

omit [Ranked L] in
private theorem Close.upper {F G : NFlag n L} {t} (h : F.Close G t) (i) :
    G.ge i ≤ F.ge (i-t) := by
  rcases le_total i t with h' | h'
  · simp [Nat.sub_eq_zero_of_le h']
  · simpa [Nat.sub_add_cancel h'] using h.2 (i-t)

private theorem band {i t k : ℕ} (h : i+1-t ≤ k ∧ k < i+1+t) :
    |(i : ℝ) - k| ≤ t := by
  rw [abs_sub_le_iff]
  constructor <;> rw [sub_le_iff_le_add] <;> norm_cast <;> omega

private theorem local_bound {t : ℕ} (h : F.Close F' t) (h' : G.Close G' t) (i j) :
    crossWeight t i j * (F.deficit G' i j + F'.deficit G i j -
      F.deficit G i j - F'.deficit G' i j) ≤
      F.eval G (fun k l => mask t i k * mask t j l * (2 * |(k:ℝ)-l|)) := by
  have eqn : F.deficit G' i j + F'.deficit G i j - F.deficit G i j - F'.deficit G' i j =
      rect (F.ge (i+1)) (F'.ge (i+1)) (G.ge (j+1)) (G'.ge (j+1)) := by
    unfold rect deficit; ring
  rw [eqn]
  refine le_trans (mul_le_mul_of_nonneg_left (rectangle
    (F.anti (Nat.le_add_right _ t)) (F.anti (Nat.sub_le _ t))
    (G.anti (Nat.le_add_right _ t)) (G.anti (Nat.sub_le _ t))
    (h.1 _) (h.upper _) (h'.1 _) (h'.upper _)) (le_max_right ..)) ?_
  rw [rect, ← eval_rect _ _ (by omega) (by omega), ← mul_assoc, ← eval_mul]
  apply eval_mono_cell
  intro k _ l _ _
  split
  next hkl =>
    have hi := band hkl.1
    have hj := band hkl.2
    simp only [mask, ite_eq_left hi, ite_eq_left hj, mul_one, one_mul, crossWeight]
    have h0 : max (|(i:ℝ)-j| - 2*t) 0 ≤ |(k:ℝ)-l| := by
      refine max_le ?_ (abs_nonneg _)
      rw [abs_sub_comm] at hj
      linarith only [hi,hj,abs_sub_le (i:ℝ) k j,abs_sub_le (k:ℝ) l j]
    linarith only [h0]
  · rw [mul_zero]
    exact mul_nonneg (mul_nonneg (mask_nonneg ..) (mask_nonneg ..)) (by positivity)

/-- Mixed difference controlled by first moment (no width hypothesis). -/
theorem cross_mixed {t : ℕ} (ht : 0 < t) (h : F.Close F' t) (h' : G.Close G' t) :
    F.cross G' t + F'.cross G t - F.cross G t - F'.cross G' t ≤ 18 * (t:ℝ)^2 * F.d1 G := by
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  simp only [cross, ← sum_add_distrib, ← sum_sub_distrib, ← mul_sub, ← mul_add]
  refine le_trans (sum_le_sum fun j _ => sum_le_sum fun i _ =>
    local_bound F G F' G' h h' i j) ?_
  simp only [← eval_sum, ← eval_abs_sub, ← eval_mul]
  apply eval_mono_cell
  intro k _ l _ _
  simp only [← sum_mul, ← mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul (mask_sum _ ht' k) (mask_sum _ ht' l)
    (sum_nonneg fun _ _ => mask_nonneg ..) (by positivity)) (by positivity)) ?_
  exact le_of_eq (by ring)

end OAI.NumberTheory.Langlands.NFlag
