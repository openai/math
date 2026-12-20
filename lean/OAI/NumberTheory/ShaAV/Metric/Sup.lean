module
public import OAI.NumberTheory.RankCircuits.EC.World

/-!
# Sup norm at a world

We write `w.sup x` for the maximum of the absolute values `w.v` across a
finite tuple `x`. For the empty tuple, this is zero. No instance is built in
order to vary the world smoothly.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.World

variable (w : World) {ι : Type*}

/-- Maximum absolute value in a finite tuple (zero if empty). -/
def sup (x : ι → ℂ) : ℝ := ⨆ i, w.v (x i)

lemma sup_of_isEmpty [IsEmpty ι] (x : ι → ℂ) : w.sup x = 0 := by
  simp [sup]

lemma sup_le_of_nonempty [Nonempty ι] {x : ι → ℂ} {r : ℝ} (h : ∀ i, w.v (x i) ≤ r) :
    w.sup x ≤ r := ciSup_le h

lemma sup_le {x : ι → ℂ} {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, w.v (x i) ≤ r) :
    w.sup x ≤ r := by
  cases isEmpty_or_nonempty ι
  · simpa [sup_of_isEmpty] using hr
  · exact w.sup_le_of_nonempty h

lemma sup_congr {w' : World} {x y : ι → ℂ} (h : ∀ i, w.v (x i) = w'.v (y i)) :
    w.sup x = w'.sup y := by simp only [sup, h]

@[simp] lemma sup_neg (x : ι → ℂ) : w.sup (-x) = w.sup x :=
  w.sup_congr (fun _ => w.v.map_neg _)

lemma sup_sub_comm (x y : ι → ℂ) : w.sup (x - y) = w.sup (y - x) := by
  rw [← neg_sub y, sup_neg]


@[simp] lemma sup_zero : w.sup (0 : ι → ℂ) = 0 := by
  cases isEmpty_or_nonempty ι
  · exact w.sup_of_isEmpty _
  · simp [sup]

variable [Finite ι]

lemma exists_eq_sup [Nonempty ι] (x : ι → ℂ) :
    ∃ i, w.v (x i) = w.sup x :=
  exists_eq_ciSup_of_finite

lemma le_sup (x : ι → ℂ) (i : ι) : w.v (x i) ≤ w.sup x :=
  le_ciSup (Set.finite_range (fun i => w.v (x i))).bddAbove i

lemma sup_lt_of_nonempty [Nonempty ι] {x : ι → ℂ} {r : ℝ} (h : ∀ i, w.v (x i) < r) :
    w.sup x < r := by
  obtain ⟨i, hi⟩ := w.exists_eq_sup x
  exact hi ▸ h i

lemma sup_lt {x : ι → ℂ} {r : ℝ} (hr : 0 < r) (h : ∀ i, w.v (x i) < r) :
    w.sup x < r := by
  cases isEmpty_or_nonempty ι
  · simpa [sup_of_isEmpty] using hr
  · exact w.sup_lt_of_nonempty h

lemma sup_nonneg (x : ι → ℂ) : 0 ≤ w.sup x := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp [sup_of_isEmpty]
  · exact (w.v.nonneg _).trans (w.le_sup x h.some)

@[simp] lemma sup_eq_zero {x : ι → ℂ} : w.sup x = 0 ↔ x = 0 := by
  refine ⟨fun h => funext fun i => ?_, by rintro rfl; exact w.sup_zero⟩
  exact w.v.eq_zero.mp (le_antisymm ((w.le_sup x i).trans h.le) (w.v.nonneg _))


attribute [mist_rule rhs] sup_nonneg
attribute [mist_rule] sup_zero sup_eq_zero sup_neg

lemma sup_pos {x : ι → ℂ} : 0 < w.sup x ↔ x ≠ 0 := by mist only

@[simp, mist_rule] lemma sup_smul (a : ℂ) (x : ι → ℂ) :
    w.sup (a • x) = w.v a * w.sup x := by
  cases isEmpty_or_nonempty ι
  · simp [sup_of_isEmpty]
  apply le_antisymm
  · refine w.sup_le_of_nonempty fun i => ?_
    change w.v (a * x i) ≤ _
    mist only [w.le_sup x i]
  · obtain ⟨i, hi⟩ := w.exists_eq_sup x
    rw [← hi, ← map_mul]
    exact w.le_sup (a • x) i

lemma sup_add (x y : ι → ℂ) :
    w.sup (x + y) ≤ w.loss 2 * max (w.sup x) (w.sup y) := by
  refine w.sup_le (by mist only) fun i => ?_
  rw [Pi.add_apply]
  exact (w.v_add _ _).trans (mul_le_mul_of_nonneg_left
    (max_le_max (w.le_sup x i) (w.le_sup y i)) (by mist only))

lemma sup_sub (x y : ι → ℂ) :
    w.sup (x - y) ≤ w.loss 2 * max (w.sup x) (w.sup y) := by
  simpa only [sub_eq_add_neg, sup_neg] using w.sup_add x (-y)

lemma sup_add_le (x y : ι → ℂ) :
    w.sup (x + y) ≤ w.sup x + w.sup y :=
  w.sup_le (add_nonneg (w.sup_nonneg _) (w.sup_nonneg _)) fun i =>
    (w.v.add_le _ _).trans (add_le_add (w.le_sup x i) (w.le_sup y i))


lemma sup_sub_le (x y : ι → ℂ) :
    w.sup (x - y) ≤ w.sup x + w.sup y := by
  simpa only [sub_eq_add_neg, sup_neg] using w.sup_add_le x (-y)

lemma sup_sum {κ : Type*} (s : Finset κ) (x : κ → ι → ℂ) {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ i ∈ s, w.sup (x i) ≤ r) :
    w.sup (∑ i ∈ s, x i) ≤ w.loss s.card * r := by
  refine w.sup_le (mul_nonneg (by cases w <;> simp [loss]) hr) fun i => ?_
  rw [Finset.sum_apply]
  exact w.v_sum _ _ hr fun j hj => (w.le_sup (x j) i).trans (h j hj)

section Ultra

variable [Mist.Ultra w.v]

lemma sup_add_ultra (x y : ι → ℂ) :
    w.sup (x + y) ≤ max (w.sup x) (w.sup y) := by
  simpa only [w.loss_ultra, one_mul] using w.sup_add x y

lemma sup_sub_ultra (x y : ι → ℂ) :
    w.sup (x - y) ≤ max (w.sup x) (w.sup y) := by
  simpa only [w.loss_ultra, one_mul] using w.sup_sub x y

@[mist_rule]
lemma sup_add_ultra' (x y : ι → ℂ) :
    w.sup (x + y) ≤ max (w.sup x) (w.sup y) ∧
    w.sup x ≤ max (w.sup (x + y)) (w.sup y) ∧
    w.sup y ≤ max (w.sup (x + y)) (w.sup x) :=
  ⟨w.sup_add_ultra _ _, by simpa using w.sup_sub_ultra (x+y) y,
    by simpa using w.sup_sub_ultra (x+y) x⟩


@[mist_rule]
lemma sup_sub_ultra' (x y : ι → ℂ) :
    w.sup (x - y) ≤ max (w.sup x) (w.sup y) ∧
    w.sup x ≤ max (w.sup (x - y)) (w.sup y) ∧
    w.sup y ≤ max (w.sup (x - y)) (w.sup x) := by
  simpa only [sub_eq_add_neg, sup_neg] using w.sup_add_ultra' x (-y)

lemma sup_eq_of_sub_lt {x y : ι → ℂ} (h : w.sup (x - y) < w.sup y) :
    w.sup x = w.sup y := by mist only [h]

end Ultra

omit [Finite ι]

section Arch

lemma sup_eq_norm_map [Fintype ι] (g : ℂ ≃+* ℂ) (x : ι → ℂ) :
    (inf g).sup x = ‖fun i => g (x i)‖ := by
  apply le_antisymm
  · exact (inf g).sup_le (norm_nonneg _) fun i => norm_le_pi_norm (fun i => g (x i)) i
  · exact (pi_norm_le_iff_of_nonneg ((inf g).sup_nonneg _)).mpr fun i => (inf g).le_sup x i

lemma sup_one_eq_norm [Fintype ι] (x : ι → ℂ) :
    (inf 1).sup x = ‖x‖ :=
  sup_eq_norm_map 1 x

end Arch

end OAI.NumberTheory.RankCircuits.EC.World
