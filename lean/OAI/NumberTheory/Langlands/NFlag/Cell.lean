module

public import OAI.NumberTheory.Langlands.NFlag.NFlag

/-!
# The cell calculus
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.NFlag

open Finset

variable {L : Type*} [Lattice L] [BoundedOrder L] [Ranked L]
  {n m : ℕ} (F : NFlag n L) (G : NFlag m L)

@[simp] theorem mass_bot : mass (⊥ : L) = 0 := sub_self _

theorem mass_mono : Monotone (mass (L := L)) :=
  fun _ _ h => sub_le_sub (rk_mono h) le_rfl

theorem mass_nonneg (x : L) : 0 ≤ mass x :=
  sub_nonneg_of_le (rk_mono bot_le)

theorem mass_sup_add_inf (x y : L) :
    mass (x ⊔ y) + mass (x ⊓ y) = mass x + mass y := by
  unfold mass
  linarith only [rk_sup_add_rk_inf x y]

theorem mass_sub_inf (x y : L) :
    mass x - mass (x ⊓ y) = gap x y := by
  unfold mass gap
  ring

theorem mass_inc_inf_mono {a b x y : L} (h : b ≤ a) (hxy : x ≤ y) :
    mass (a ⊓ x) - mass (b ⊓ x) ≤ mass (a ⊓ y) - mass (b ⊓ y) := by
  have hh (z : L) : a ⊓ z ⊓ b = b ⊓ z := by
    rw [inf_comm _ b, ← inf_assoc, inf_eq_left.mpr h]
  rw [← hh, ← hh y, mass_sub_inf, mass_sub_inf]
  exact gap_mono_left (inf_le_inf le_rfl hxy) _

@[simp] theorem slice_top : F.slice ⊤ = F.tr := by simp [slice, tr]

theorem dot_comm : F.dot G = G.dot F := by
  simp only [dot, slice]
  rw [sum_comm]
  simp only [inf_comm]

theorem cost_comm : F.cost G = G.cost F := by
  rw [cost, cost, add_comm, dot_comm]

theorem d2_comm : F.d2 G = G.d2 F := by rw [d2, d2, cost_comm]

theorem cell_comm (i j) : F.cell G i j = G.cell F j i := by
  simp only [cell, inf_comm]
  ring

theorem cell_nonneg (i j) : 0 ≤ F.cell G i j :=
  sub_nonneg.mpr (mass_inc_inf_mono (F.anti i.le_succ) (G.anti j.le_succ))

theorem eval_comm (f) :
    F.eval G f = G.eval F (fun j i => f i j) := by
  unfold eval
  rw [sum_comm]
  simp_rw [cell_comm F]

theorem eval_mono_cell {f g} (h : ∀ i, i ≤ n → ∀ j, j ≤ m →
    0 < F.cell G i j → f i j ≤ g i j) :
    F.eval G f ≤ F.eval G g := by
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  rcases (F.cell_nonneg G i j).eq_or_lt with heq | hpos
  · rw [← heq, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (h i (Nat.lt_succ_iff.mp (mem_range.mp hi))
      j (Nat.lt_succ_iff.mp (mem_range.mp hj)) hpos) hpos.le

@[simp] theorem eval_zero : F.eval G (fun _ _ => 0) = 0 := by simp [eval]


theorem eval_nonneg {f} (h : ∀ i j, 0 ≤ f i j) : 0 ≤ F.eval G f :=
  (F.eval_zero G).symm.le.trans (F.eval_mono_cell G fun i _ j _ _ => h i j)

theorem eval_add (f g : ℕ → ℕ → ℝ) :
    F.eval G (fun i j => f i j + g i j) = F.eval G f + F.eval G g := by
  simp [eval, mul_add, sum_add_distrib]

theorem eval_sub (f g : ℕ → ℕ → ℝ) :
    F.eval G (fun i j => f i j - g i j) = F.eval G f - F.eval G g := by
  simp [eval, mul_sub, sum_sub_distrib]

theorem eval_mul (x : ℝ) (f : ℕ → ℕ → ℝ) :
    F.eval G (fun i j => x * f i j) = x * F.eval G f := by
  simp [eval, mul_sum, mul_left_comm]

theorem eval_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℕ → ℝ) :
    F.eval G (fun i j => ∑ k ∈ s, f k i j) = ∑ k ∈ s, F.eval G (f k) := by
  simp only [eval, mul_sum]
  rw [sum_comm (s := s)]
  congr 1
  ext i
  rw [sum_comm]

theorem eval_congr {f g} (h : ∀ i, i ≤ n → ∀ j, j ≤ m →
    0 < F.cell G i j → f i j = g i j) :
    F.eval G f = F.eval G g :=
  le_antisymm (F.eval_mono_cell G fun i hi j hj p => (h i hi j hj p).le)
    (F.eval_mono_cell G fun i hi j hj p => (h i hi j hj p).ge)



theorem sum_tail_sub (n : ℕ) (f : ℕ → ℝ) (hf : ∀ i, n < i → f i = 0) (k : ℕ) :
    ∑ i ∈ range (n+1), (if k ≤ i then f i - f (i+1) else 0) = f k := by
  rw [← sum_filter, show ((range (n+1)).filter fun i => k ≤ i) = Ico k (n+1) by
    ext; simp [and_comm]]
  by_cases h : k ≤ n
  · rw [sum_Ico_eq_sub _ (Nat.le_succ_of_le h), sum_range_sub', sum_range_sub',
      hf _ n.lt_succ_self]
    ring
  · have hk : n < k := Nat.lt_of_not_ge h
    rw [Ico_eq_empty_of_le hk, sum_empty, hf _ hk]

theorem cell_tail_right (i l) :
    ∑ j ∈ range (m+1), (if l ≤ j then F.cell G i j else 0) =
      mass (F.ge i ⊓ G.ge l) - mass (F.ge (i+1) ⊓ G.ge l) :=
  sum_tail_sub m (fun j => mass (F.ge i ⊓ G.ge j) - mass (F.ge (i+1) ⊓ G.ge j))
    (by intro j h; simp [G.ge_eq_bot h]) l

theorem cell_sum_right (i) :
    ∑ j ∈ range (m+1), F.cell G i j = mass (F.ge i) - mass (F.ge (i+1)) := by
  simpa using F.cell_tail_right G i 0

theorem eval_tail (k l : ℕ) :
    F.eval G (fun i j => if k ≤ i ∧ l ≤ j then 1 else 0) =
      mass (F.ge k ⊓ G.ge l) := by
  simp only [eval, mul_ite, mul_one, mul_zero]
  refine Eq.trans ?_ (sum_tail_sub n (fun i => mass (F.ge i ⊓ G.ge l)) ?_ k)
  · refine sum_congr rfl fun i _ => ?_
    split
    · rename_i h; simp only [h, true_and]
      exact F.cell_tail_right G i l
    · rename_i h; simp [h]
  · intro i h; simp [F.ge_eq_bot h]

theorem eval_left (f : ℕ → ℝ) :
    F.eval G (fun i _ => f i) =
      ∑ i ∈ range (n+1), (mass (F.ge i) - mass (F.ge (i+1))) * f i := by
  simp only [eval, ← sum_mul, cell_sum_right]

theorem eval_const (x : ℝ) :
    F.eval G (fun _ _ => x) = mass (⊤ : L) * x := by
  rw [eval_left, ← sum_mul, sum_range_sub' (fun i => mass (F.ge i))]
  simp

/-- Discrete integration by parts. -/
theorem sum_sub_mul (f g : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range (n+1), (f i - f (i+1)) * g i =
    f 0 * g 0 + (∑ i ∈ range n, f (i+1) * (g (i+1) - g i)) - f (n+1) * g n := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    ring


theorem eval_score : F.eval G (fun i _ => i) = F.tr := by
  rw [eval_left, sum_sub_mul (fun i => mass (F.ge i))]
  simp [tr]

theorem eval_mul_score : F.eval G (fun i j => i * (j : ℝ)) = F.dot G := by
  have inner (i : ℕ) :
      ∑ j ∈ range (m+1), F.cell G i j * ((i : ℝ) * j) =
      ∑ j ∈ range m, (mass (F.ge i ⊓ G.ge (j+1)) -
        mass (F.ge (i+1) ⊓ G.ge (j+1))) * i := by
    unfold cell
    rw [sum_sub_mul (fun j => mass (F.ge i ⊓ G.ge j) - mass (F.ge (i+1) ⊓ G.ge j))]
    simp [mul_add]
  simp_rw [eval, inner]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_sub_mul (fun i => mass (F.ge i ⊓ G.ge (j+1)))]
  simp [slice]

theorem cell_self (i j : ℕ) (h : i ≠ j) :
    F.cell F i j = 0 := by
  have H : ∀ a b : ℕ, a < b → F.cell F a b = 0 := by
    intro a b hab
    repeat' first | unfold cell | rw [inf_eq_right.mpr (F.anti (by omega))]
    simp
  rcases h.lt_or_gt with h|h
  · exact H _ _ h
  · rw [cell_comm]; exact H _ _ h


theorem eval_sq_score : F.eval G (fun i _ => (i : ℝ)^2) = F.energy := by
  rw [eval_left, ← eval_left F F, energy, ← eval_mul_score]
  refine eval_congr _ _ fun i _ j _ h => ?_
  have : i = j := by
    by_contra hne; exact h.ne' (F.cell_self i j hne)
  rw [this, pow_two]

theorem energy_eq :
    F.energy = ∑ i ∈ range n, mass (F.ge (i+1)) * (2 * i + 1) := by
  rw [← eval_sq_score F F, eval_left, sum_sub_mul (fun i => mass (F.ge i))]
  simp only [at_end, mass_bot, Nat.cast_zero, Nat.cast_add, Nat.cast_one,
    zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, sub_zero, zero_add]
  exact sum_congr rfl fun _ _ => by ring

theorem eval_sq_sub : F.eval G (fun i j => ((i : ℝ) - j)^2) = F.cost G := by
  simp_rw [show ∀ x y : ℝ, (x-y)^2 = x^2+y^2-2*(x*y) from by intros; ring]
  rw [eval_sub, eval_add, eval_mul, eval_mul_score, eval_sq_score, eval_comm, eval_sq_score]
  rfl

theorem cost_nonneg : 0 ≤ F.cost G :=
  (F.eval_nonneg G fun i j => sq_nonneg ((i : ℝ)-j)).trans_eq (F.eval_sq_sub G)

theorem d2_nonneg : 0 ≤ F.d2 G := Real.sqrt_nonneg _

@[simp] theorem d2_sq : (F.d2 G)^2 = F.cost G :=
  Real.sq_sqrt (F.cost_nonneg G)

end OAI.NumberTheory.Langlands.NFlag

