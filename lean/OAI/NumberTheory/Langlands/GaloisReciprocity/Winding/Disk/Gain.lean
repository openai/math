module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.Spread

/-!
# Stack and tax bookkeeping
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk

variable {X : Type} [Lattice X] [Ranked X]
variable (x : X) (y : ℕ → X)

omit [Ranked X] in
lemma stack_le {z : X} {n} (hx : x ≤ z) (hy : ∀ i < n, y i ≤ z) : stack x y n ≤ z := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    exact sup_le (ih fun i hi => hy i (by omega)) (hy n (by omega))

omit [Ranked X] in
lemma stack_ge (n) : x ≤ stack x y n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans le_sup_left

omit [Ranked X] in
lemma le_stack {i n} (hi : i < n) : y i ≤ stack x y n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h | rfl
    · exact (ih h).trans le_sup_left
    · exact le_sup_right

@[simp] lemma gain_zero : gain x y 0 = 0 := sub_self _

lemma gain_succ (n) :
    gain x y (n+1) = gain x y n + gap (y n) (stack x y n) := by
  rw [gain,stack,gain,gap_eq,sup_comm]
  ring

lemma gain_step (n) : gain x y (n+1) ≤ gain x y n + gap (y n) x := by
  rw [gain_succ]
  gcongr
  exact gap_anti_right (stack_ge ..) _

lemma gain_via (n) (z : X) : gain x y n ≤ gain z y n + gap z x := by
  calc
    _ ≤ gap (stack z y n) x := by
      rw [gain,gap_eq]
      exact sub_le_sub (rk_mono (stack_le x y le_sup_right
        (fun i hi => (le_stack z y hi).trans le_sup_left))) le_rfl
    _ ≤ gap (stack z y n) z + gap z x := gap_triangle ..
    _ = _ := by rw [gap_eq,sup_eq_left.mpr (stack_ge ..),gain]

lemma gain_le {c : ℝ} {n} (h : ∀ i < n, gap (y i) x ≤ c) : gain x y n ≤ n*c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (gain_step x y n).trans
      (add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega)))

variable {a : ℝ}

@[simp] lemma tax_zero (t : ℕ → ℝ) (a) : tax t a 0 = 0 := Finset.sum_range_zero _

lemma tax_succ (t : ℕ → ℝ) (a) (k) : tax t a (k+1) = tax t a k + a^2 * k * t k :=
  Finset.sum_range_succ ..

lemma tax_half {n : ℕ} {t} (ha : n*a = 1) (ht : ∀ i < n, t i ≤ 1+a) :
    tax t a n ≤ 1/2 := by
  calc
    _ ≤ n*a * (n*a - a) * (1+a) / 2 := by
      clear ha
      induction n with
      | zero => simp
      | succ n ih =>
        rw [tax_succ,Nat.cast_succ]
        refine (add_le_add (ih (fun i hi => ht i (by omega)))
          (mul_le_mul_of_nonneg_left (ht n (by omega)) (by positivity))).trans_eq ?_
        ring
    _ ≤ _ := by rw [ha]; linarith only [sq_nonneg a]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk
