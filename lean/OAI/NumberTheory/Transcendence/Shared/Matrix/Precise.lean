module

public import OAI.NumberTheory.Transcendence.Shared.MatOp

/-!
# Precision budgets

A submultiplicative norm on pairs of matrices controlling both
size and accuracy, with tunable precision parameter.

`Precise c s A B` uses logarithmic parameters for precision `c`
and overall size `s`. It entails operator norm bounds:

* `‖A‖, ‖B‖ ≤ exp s` and
* `‖A - B‖ ≤ exp (s - c)`.

It follows from such bounds with a constant amount of slack on
size. It composes cleanly: matrix multiplication or Kronecker
product add size budgets for fixed precision. We set up the bound
rowwise so as to work well with blocks.

See also `OAI.NumberTheory.Transcendence.MatrixApprox.Near` for approximation up to
rank, with entrywise bounds instead and a different trade-off.
-/

@[expose] public section
noncomputable section

namespace Matrix

open Real (exp)
open Finset
open scoped Matrix.Norms.Operator Kronecker

variable {m n p q R S ι : Type*}
variable {c c' s t : ℝ}

/-- `max` of two norms plus penalty for disagreement. -/
def pairWeight (c : ℝ) [SeminormedAddCommGroup R] (a b : R) : ℝ :=
  max ‖a‖ ‖b‖ + exp c * ‖a - b‖

/-- Precision bound, i.e. operator norm for the entrywise pair weight. -/
def Precise (c s : ℝ) [SeminormedAddCommGroup R] [Fintype n]
    (A B : Matrix m n R) : Prop :=
  ∀ i, ∑ j, pairWeight c (A i j) (B i j) ≤ exp s

section

variable [SeminormedAddCommGroup R] (c) (a b u v : R)

theorem pairWeight_comm : pairWeight c a b = pairWeight c b a := by
  rw [pairWeight, pairWeight, max_comm, norm_sub_rev]

@[simp] theorem pairWeight_self : pairWeight c a a = ‖a‖ := by simp [pairWeight]

theorem pairWeight_nonneg : 0 ≤ pairWeight c a b := by unfold pairWeight; positivity
theorem norm_le_pairWeight : ‖a‖ ≤ pairWeight c a b :=
  le_add_of_le_of_nonneg (le_max_left ..) (by positivity)

theorem scaled_le_pairWeight : exp c * ‖a - b‖ ≤ pairWeight c a b :=
  le_add_of_nonneg_left (by positivity)

theorem pairWeight_le : pairWeight c a b ≤ ‖a‖ + (1 + exp c) * ‖a - b‖ := by
  rw [pairWeight, norm_sub_rev, add_mul, one_mul, ← add_assoc]
  exact add_le_add_left (max_le (le_add_of_nonneg_right (norm_nonneg _))
    (norm_le_norm_add_norm_sub' _ _)) _

theorem pairWeight_mono (h : c ≤ c') : pairWeight c a b ≤ pairWeight c' a b :=
  add_le_add_right (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h) (norm_nonneg _)) _

@[simp] theorem pairWeight_neg : pairWeight c (-a) (-b) = pairWeight c a b := by
  rw [pairWeight, pairWeight, neg_sub_neg, norm_sub_rev, norm_neg, norm_neg]

theorem pairWeight_add :
    pairWeight c (a + u) (b + v) ≤ pairWeight c a b + pairWeight c u v := by
  unfold pairWeight
  rw [add_add_add_comm, ← mul_add, add_sub_add_comm]
  gcongr
  · apply max_le <;> refine (norm_add_le ..).trans ?_ <;> gcongr <;> simp
  · exact norm_add_le ..

theorem pairWeight_trans : pairWeight c a v ≤ pairWeight c a b + pairWeight c b v := by
  unfold pairWeight
  rw [add_add_add_comm, ← mul_add]
  gcongr
  · exact max_le (le_add_of_le_of_nonneg (le_max_left ..) (by positivity))
      (le_add_of_nonneg_of_le (by positivity) (le_max_right ..))
  · rw [← sub_add_sub_cancel a b v]
    exact norm_add_le ..

theorem pairWeight_sum (u : Finset ι) (a b : ι → R) :
    pairWeight c (∑ i ∈ u, a i) (∑ i ∈ u, b i) ≤ ∑ i ∈ u, pairWeight c (a i) (b i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert i u hi ih =>
    rw [sum_insert hi, sum_insert hi, sum_insert hi]
    exact (pairWeight_add ..).trans (add_le_add_right ih _)

end

theorem pairWeight_mul [NonUnitalSeminormedRing R] (c : ℝ) (a b u v : R) :
    pairWeight c (a * u) (b * v) ≤ pairWeight c a b * pairWeight c u v := by
  unfold pairWeight
  rw [add_mul, mul_add, add_assoc]
  refine add_le_add (max_le ?_ ?_) ?_
  · refine (norm_mul_le ..).trans ?_
    gcongr <;> simp
  · refine (norm_mul_le ..).trans ?_
    gcongr <;> simp
  · rw [mul_left_comm _ (exp c), mul_assoc, ← mul_add, ← sub_add_sub_cancel _ (a * v),
        ← mul_sub, ← sub_mul]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    refine (norm_add_le ..).trans (add_le_add ((norm_mul_le ..).trans ?_)
      ((norm_mul_le ..).trans ?_))
    · gcongr; exact le_max_left ..
    · gcongr; exact le_add_of_le_of_nonneg (le_max_right ..) (by positivity)

theorem pairWeight_prod [SeminormedCommRing R] [NormOneClass R]
    (c : ℝ) (u : Finset ι) (a b : ι → R) :
    pairWeight c (∏ i ∈ u, a i) (∏ i ∈ u, b i) ≤ ∏ i ∈ u, pairWeight c (a i) (b i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert i u hi ih =>
    rw [prod_insert hi, prod_insert hi, prod_insert hi]
    exact (pairWeight_mul ..).trans (mul_le_mul_of_nonneg_left ih (pairWeight_nonneg ..))

namespace Precise

variable [Fintype n]

section

variable [SeminormedAddCommGroup R] {A B : Matrix m n R}

theorem mono (h : Precise c s A B) (hst : s ≤ t) : Precise c t A B :=
  fun i => (h i).trans (Real.exp_le_exp.mpr hst)

theorem weaken (h : Precise c s A B) (hc : c' ≤ c) : Precise c' s A B :=
  fun i => (sum_le_sum fun _ _ => pairWeight_mono _ _ _ hc).trans (h i)

theorem symm (h : Precise c s A B) : Precise c s B A :=
  fun i => le_trans (sum_le_sum fun _ _ => (pairWeight_comm ..).le) (h i)

theorem zero : Precise c s (0 : Matrix m n R) 0 := by intro; simp [(Real.exp_pos _).le]

theorem neg (h : Precise c s A B) : Precise c s (-A) (-B) := by intro i; simpa using h i

section

variable [Fintype m]

theorem refl (ha : ‖A‖ ≤ exp s) : Precise c s A A := by
  intro i
  simpa using (A.row_le_opNorm i).trans ha

omit [Fintype n] in
theorem one [One R] [NormOneClass R] [DecidableEq m] :
    Precise c 0 (1 : Matrix m m R) 1 :=
  refl (by rw [Real.exp_zero]; exact opNorm_one_le)

theorem left (h : Precise c s A B) : ‖A‖ ≤ exp s :=
  (opNorm_le_iff (Real.exp_pos _).le).mpr fun i =>
    (sum_le_sum fun _ _ => norm_le_pairWeight ..).trans (h i)

theorem right (h : Precise c s A B) : ‖B‖ ≤ exp s := h.symm.left

theorem error (h : Precise c s A B) : ‖A - B‖ ≤ exp (s - c) := by
  refine (opNorm_le_iff (Real.exp_pos _).le).mpr fun i => ?_
  rw [Real.exp_sub, le_div_iff₀' (Real.exp_pos _), mul_sum]
  exact (sum_le_sum fun _ _ => scaled_le_pairWeight ..).trans (h i)

theorem of_norm (h : ‖A‖ + (1 + exp c) * ‖A - B‖ ≤ exp s) : Precise c s A B := by
  refine fun i => (sum_le_sum fun _ _ => pairWeight_le ..).trans (le_trans ?_ h)
  rw [sum_add_distrib, ← mul_sum]
  exact add_le_add (A.row_le_opNorm i)
    (mul_le_mul_of_nonneg_left ((A - B).row_le_opNorm i) (by positivity))

/-- Start a precision budget from ordinary operator norm bounds,
spending two units of overhead. -/
theorem of_error (hc : 0 ≤ c) (h : ‖A‖ ≤ exp s) (he : ‖A - B‖ ≤ exp (s - c)) :
    Precise c (s + 2) A B := by
  apply of_norm
  calc
    _ ≤ exp s + (1 + exp c) * exp (s - c) := by gcongr
    _ ≤ exp s * (2 + 1) := by
      rw [add_mul, one_mul, ← Real.exp_add, add_sub_cancel]
      linarith [Real.exp_le_exp.mpr (sub_le_self s hc)]
    _ ≤ exp (s + 2) := by
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le

end

theorem add {A' B' : Matrix m n R}
    (h : Precise c s A B) (h' : Precise c t A' B')
    {u : ℝ} (hu : exp s + exp t ≤ exp u) :
    Precise c u (A + A') (B + B') := by
  intro i
  refine (sum_le_sum fun _ _ => pairWeight_add ..).trans ?_
  rw [sum_add_distrib]
  exact (add_le_add (h i) (h' i)).trans hu

theorem trans {D : Matrix m n R}
    (h : Precise c s A B) (h' : Precise c t B D)
    {u : ℝ} (hu : exp s + exp t ≤ exp u) :
    Precise c u A D := by
  intro i
  refine (sum_le_sum fun j _ => pairWeight_trans _ _ (B i j) _).trans ?_
  rw [sum_add_distrib]
  exact (add_le_add (h i) (h' i)).trans hu

theorem sum {A B : ι → Matrix m n R} {u : Finset ι} {f : ι → ℝ}
    (h : ∀ k ∈ u, Precise c (f k) (A k) (B k)) (hf : ∑ k ∈ u, exp (f k) ≤ exp s) :
    Precise c s (∑ k ∈ u, A k) (∑ k ∈ u, B k) := by
  intro i
  simp only [Matrix.sum_apply]
  refine (sum_le_sum fun _ _ => pairWeight_sum ..).trans ?_
  rw [sum_comm]
  exact (sum_le_sum fun k hk => h k hk i).trans hf

theorem submatrix [Fintype q] (h : Precise c s A B)
    (u : p → m) {v : q → n} (hv : Function.Injective v) :
    Precise c s (A.submatrix u v) (B.submatrix u v) := by
  intro i
  let f j := pairWeight c (A (u i) j) (B (u i) j)
  simpa only [sum_map] using! (sum_le_sum_of_subset_of_nonneg
    (subset_univ (univ.map ⟨v, hv⟩)) (f := f)
    (fun _ _ _ => pairWeight_nonneg ..)).trans (h (u i))

theorem reindex [Fintype q] (h : Precise c s A B) (u : m ≃ p) (v : n ≃ q) :
    Precise c s (A.reindex u v) (B.reindex u v) :=
  h.submatrix _ v.symm.injective

theorem map_bound [SeminormedAddCommGroup S] (h : Precise c s A B)
    {F : Type*} [FunLike F R S] [AddMonoidHomClass F R S] (f : F)
    (hf : ∀ x, ‖f x‖ ≤ exp t * ‖x‖) :
    Precise c (t + s) (A.map f) (B.map f) := by
  intro i
  rw [Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h i) (Real.exp_pos _).le)
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [pairWeight, pairWeight, map_apply, map_apply, ← map_sub, mul_add,
    mul_left_comm (exp t), mul_max_of_nonneg _ _ (Real.exp_pos _).le]
  exact add_le_add (max_le_max (hf _) (hf _))
    (mul_le_mul_of_nonneg_left (hf _) (Real.exp_pos _).le)

theorem map [SeminormedAddCommGroup S] (h : Precise c s A B)
    {F : Type*} [FunLike F R S] [AddMonoidHomClass F R S] (f : F)
    (hf : ∀ x, ‖f x‖ ≤ ‖x‖) :
    Precise c s (A.map f) (B.map f) := by
  simpa using h.map_bound (t := 0) f (by simpa)

theorem blockDiagonal [Fintype p] [DecidableEq p] {A B : p → Matrix m n R}
    (h : ∀ k, Precise c s (A k) (B k)) :
    Precise c s (blockDiagonal A) (blockDiagonal B) := by
  rintro ⟨i, k⟩
  rw [Fintype.sum_prod_type_right, sum_eq_single_of_mem k (mem_univ _)]
  · simpa using h k i
  intro l _ hl
  simp [blockDiagonal_apply, Ne.symm hl]

omit [Fintype n] in
theorem blockDiagonal' [Fintype p] [DecidableEq p] {m n : p → Type*}
    [∀ k, Fintype (n k)] {A B : ∀ k, Matrix (m k) (n k) R}
    (h : ∀ k, Precise c s (A k) (B k)) :
    Precise c s (blockDiagonal' A) (blockDiagonal' B) := by
  rintro ⟨k, i⟩
  rw [Fintype.sum_sigma, sum_eq_single_of_mem k (mem_univ _)]
  · simpa using h k i
  intro l _ hl
  simp [blockDiagonal'_apply_ne _ _ _ (Ne.symm hl)]

theorem fromRows {A' B' : Matrix p n R}
    (h : Precise c s A B) (h' : Precise c s A' B') :
    Precise c s (fromRows A A') (fromRows B B') := by
  rintro (i | i)
  · exact h i
  · exact h' i

theorem fromCols [Fintype q] {A' B' : Matrix m q R}
    (h : Precise c s A B) (h' : Precise c t A' B')
    {u : ℝ} (hu : exp s + exp t ≤ exp u) :
    Precise c u (fromCols A A') (fromCols B B') := by
  intro i
  rw [Fintype.sum_sum_type]
  exact (add_le_add (h i) (h' i)).trans hu

theorem entry (h : Precise c s A B) (i : m) (j : n) :
    pairWeight c (A i j) (B i j) ≤ exp s :=
  (single_le_sum (fun _ _ => pairWeight_nonneg ..) (mem_univ j)).trans (h i)

theorem of_entry (h : ∀ i j, pairWeight c (A i j) (B i j) ≤ exp s)
    (ht : (Fintype.card n : ℝ) ≤ exp t) :
    Precise c (s + t) A B := by
  intro i
  rw [add_comm, Real.exp_add]
  refine (sum_le_sum fun j _ => h i j).trans ?_
  simpa only [sum_const, card_univ, nsmul_eq_mul] using
    mul_le_mul_of_nonneg_right ht (Real.exp_pos s).le

theorem transpose [Fintype m] (h : Precise c s A B)
    (ht : (Fintype.card m : ℝ) ≤ exp t) :
    Precise c (s + t) Aᵀ Bᵀ :=
  of_entry (fun _ _ => h.entry ..) ht

end

section

variable [NonUnitalSeminormedRing R] {A B : Matrix m n R} [Fintype q]

theorem mul {A' B' : Matrix n q R}
    (h : Precise c s A B) (h' : Precise c t A' B') :
    Precise c (s + t) (A * A') (B * B') := by
  intro i
  rw [Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h i) (Real.exp_pos _).le)
  refine (sum_le_sum fun _ _ => pairWeight_sum ..).trans ?_
  rw [sum_comm, sum_mul]
  apply sum_le_sum
  intro k _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h' k) (pairWeight_nonneg ..))
  rw [mul_sum]
  exact sum_le_sum fun _ _ => pairWeight_mul ..

theorem kronecker {A' B' : Matrix p q R}
    (h : Precise c s A B) (h' : Precise c t A' B') :
    Precise c (s + t) (A ⊗ₖ A') (B ⊗ₖ B') := by
  rintro ⟨i, k⟩
  rw [Real.exp_add]
  refine le_trans ?_ (mul_le_mul (h i) (h' k)
    (sum_nonneg fun _ _ => pairWeight_nonneg ..) (Real.exp_pos _).le)
  rw [Fintype.sum_prod_type, sum_mul_sum]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => pairWeight_mul ..

end

section

variable [SeminormedRing R] [NormOneClass R] [DecidableEq n]

theorem pow {A B : Matrix n n R} (h : Precise c s A B) (e : ℕ) :
    Precise c (e * s) (A ^ e) (B ^ e) := by
  induction e with
  | zero => simp only [Nat.cast_zero, zero_mul, pow_zero]; exact one
  | succ e ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul h

theorem list_prod {l : List ι} {A B : ι → Matrix n n R} {f : ι → ℝ}
    (h : ∀ k ∈ l, Precise c (f k) (A k) (B k)) :
    Precise c (l.map f).sum (l.map A).prod (l.map B).prod := by
  induction l with
  | nil => simpa using (one (R := R) (m := n) (c := c))
  | cons k l ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    exact (h k List.mem_cons_self).mul (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

end

open OAI.NumberTheory.Transcendence.MatrixApprox

omit [Fintype n] in
theorem piKronecker [Fintype ι] [DecidableEq ι] [SeminormedCommRing R] [NormOneClass R]
    {m n : ι → Type*} [∀ i, Fintype (n i)]
    {A B : ∀ i, Matrix (m i) (n i) R} {f : ι → ℝ}
    (h : ∀ i, Precise c (f i) (A i) (B i)) :
    Precise c (∑ i, f i) (piKronecker A) (piKronecker B) := by
  intro x
  rw [Real.exp_sum]
  refine le_trans ?_ (prod_le_prod₀ ?_ (fun i _ => h i (x i)))
  · rw [Fintype.prod_sum]
    exact sum_le_sum fun _ _ => pairWeight_prod ..
  · exact fun _ _ => sum_nonneg fun _ _ => pairWeight_nonneg ..

end Precise
end Matrix
