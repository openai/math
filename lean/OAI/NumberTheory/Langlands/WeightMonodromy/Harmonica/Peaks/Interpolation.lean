module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Instances.Matrix

/-!
# Independent translates via weighted determinant maximization

For P7, Section "Independent translates of a large prime sum".
The main construction of the section is encapsulated in `Problem.interpolation`.
We adapt it to a family of box-filtered signals.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Peaks

open Real

/-- `log (1+x)` on the relevant range. -/
@[expose] public def L (x : ℝ) : ℝ := log (1 + x)

public lemma L_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ L x :=
  log_nonneg (le_add_of_nonneg_right hx)

public lemma exp_L {x : ℝ} (hx : 0 ≤ x) : exp (L x) = 1 + x :=
  exp_log (by positivity)

/-- Abstract data for selecting independent translates.
`l t` is the log cost of frequency `t`; `F t r` is a filtered signal, with
regularity controlled by the next filter. For each frequency the growth
exponent is at most `β`, but at filter 0, no estimate uniform in frequency
with the specified cost and polynomial losses holds. -/
public structure Problem (β : ℝ) (l : ℝ → ℝ) (F : ℝ → ℕ → ℝ → ℂ) : Prop where
  cost (t) : 0 ≤ l t
  continuous (t r) : Continuous (F t r)
  weak (t) (s : ℝ) (hs : β < s) :
    ∃ B : ℝ, ∀ r x, ‖F t r x‖ ≤ exp (B + s * x)
  crude (k : ℕ) :
    ∃ B : ℝ, ∀ t r (x y : ℝ), 0 ≤ x → |y - x| ≤ k →
      ‖F t r y‖ ≤ exp (B + (β + 1 / 2) * x + L x)
  fail (p A : ℝ) :
    ∃ t x, 0 ≤ x ∧ exp (A + l t + β * x + p * L x) < ‖F t 0 x‖
  regular (t r x y) (hxy : |y - x| ≤ 1) (M : ℝ)
      (hn : ∀ z, |z - x| ≤ 2 → ‖F t (r + 1) z‖ ≤ M) :
    ‖F t r y - F t r x‖ ≤ (r + 2 : ℝ) ^ 2 * M * |y - x|

/-- Stable interpolation along an arithmetic progression of unit spacing,
with control on the center, frequency cost, coefficients, and error. -/
public structure Interpolation (β : ℝ) (l : ℝ → ℝ) (F : ℝ → ℕ → ℝ → ℂ)
    (k : ℕ) (C : ℝ) where
  t : ℝ
  r : ℕ
  T : ℝ
  q : ℝ
  c : Fin k → Fin k → ℂ
  lower : C * log T ≤ q
  upper : C * q ≤ T
  cost : l t ≤ T / 2 - 100 * q
  coeff (i j) : ‖c i j‖ ≤ exp (-β * T - l t - 110 * q)
  peak (i j : Fin k) (u : ℝ) (hu : |u - i.val| ≤ exp (-4 * q)) :
    ‖(∑ a, F t r (T + a.val - u) * c a j) -
      if i = j then 1 else 0‖ ≤ exp (-2 * q)

/-! Some elementary bounds in exponential form. -/

public lemma mul_bound {a b : ℂ} {u v : ℝ}
    (ha : ‖a‖ ≤ exp u) (hb : ‖b‖ ≤ exp v) :
    ‖a * b‖ ≤ exp (u + v) := by
  rw [norm_mul, exp_add]
  exact mul_le_mul ha hb (norm_nonneg _) (exp_pos _).le

public lemma sum_bound {ι : Type*} {s : Finset ι} {a : ι → ℂ} {u v : ℝ}
    (hv : (s.card : ℝ) ≤ exp v) (h : ∀ i ∈ s, ‖a i‖ ≤ exp u) :
    ‖∑ i ∈ s, a i‖ ≤ exp (v + u) := by
  calc
    _ ≤ ∑ _i ∈ s, exp u := norm_sum_le_of_le _ h
    _ = s.card * exp u := by simp
    _ ≤ _ := by rw [exp_add]; gcongr

public lemma sum_fin_bound {k : ℕ} {a : Fin k → ℂ} {u v : ℝ}
    (hv : (k : ℝ) ≤ exp v) (h : ∀ i, ‖a i‖ ≤ exp u) :
    ‖∑ i, a i‖ ≤ exp (v + u) :=
  sum_bound (by simpa) (fun _ _ => h _)

/-!
## Toeplitz determinants and condensation

Matrix ingredients for the independent-translates step of P7.
The needed condensation identity is proved directly (in the case of a
nonvanishing corner minor).
-/

section Matrices

variable {n : ℕ}

open Matrix

/-- Two-by-two minor of the adjugate, when its top left entry doesn't vanish. -/
private lemma adj_minor (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (i j : Fin n)
    (hA : (A.submatrix Fin.succ Fin.succ).det ≠ 0) :
    A.adjugate 0 0 * A.adjugate i.succ j.succ -
      A.adjugate 0 j.succ * A.adjugate i.succ 0 =
      A.det * (A.submatrix Fin.succ Fin.succ).adjugate i j := by
  let B := A.submatrix Fin.succ Fin.succ
  have corner : A.adjugate 0 0 = B.det := by
    rw [adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_zero]
    simp [B]
  -- Want a minor of two columns of the adjugate; take a combination
  -- eliminating the first row.
  let y : Fin (n + 1) → ℂ :=
    A.adjugate 0 0 • Pi.single j.succ 1 - A.adjugate 0 j.succ • Pi.single 0 1
  let x := A.adjugate *ᵥ y
  have entry (k) : x k = A.adjugate 0 0 * A.adjugate k j.succ -
      A.adjugate 0 j.succ * A.adjugate k 0 := by
    unfold x y
    rw [mulVec_sub, mulVec_smul, mulVec_smul, mulVec_single_one, mulVec_single_one]
    rfl
  have zero : x 0 = 0 := by rw [entry, mul_comm, sub_self]
  have full : A *ᵥ x = A.det • y := by
    rw [show x = A.adjugate *ᵥ y from rfl, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
  -- Delete the zero slot and use the smaller adjugate to solve the system.
  have tail : B *ᵥ (x ∘ Fin.succ) = A.det • (B.det • Pi.single j 1) := by
    funext k
    have h := congrFun full k.succ
    rw [mulVec, dotProduct, Fin.sum_univ_succ, zero, mul_zero, zero_add] at h
    dsimp only [B, mulVec, dotProduct, Function.comp_apply, submatrix_apply]
    rw [h]
    simp [y, Pi.single_apply, corner, B]
  have reduced := congrArg (fun v => B.adjugate *ᵥ v) tail
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_smul, mulVec_smul,
    mulVec_single_one, smul_comm A.det] at reduced
  rw [← entry]
  exact mul_left_cancel₀ hA (congrFun reduced i)

/-- Matrix of translates. -/
private def table (f : ℝ → ℂ) (n : ℕ) (x : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  of fun i j => f (x + j.val - i.val)

variable (f : ℝ → ℂ)

private lemma det_table_one (x : ℝ) : (table f 1 x).det = f x := by
  simp [table]

private lemma continuous_det_table (h : Continuous f) (n : ℕ) :
    Continuous fun x => (table f n x).det := by
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  simp only [table, of_apply]
  fun_prop

private lemma delete_first (n : ℕ) (x : ℝ) :
    (table f (n + 1) x).submatrix Fin.succ Fin.succ = table f n x := by
  ext i j : 2
  simp only [submatrix_apply, table, of_apply, Fin.val_succ, Nat.cast_add]
  ring_nf

private lemma delete_last (n : ℕ) (x : ℝ) :
    (table f (n + 1) x).submatrix Fin.castSucc Fin.castSucc = table f n x := rfl

private lemma condensation (n : ℕ) (x : ℝ) (h : (table f (n + 1) x).det ≠ 0) :
    (table f (n + 1) x).det ^ 2 =
    (table f (n + 1) (x + 1)).det * (table f (n + 1) (x - 1)).det +
      (table f (n + 2) x).det * (table f n x).det := by
  have hj := adj_minor (table f (n + 2) x) (Fin.last n) (Fin.last n)
    (by rw [delete_first]; exact h)
  have plus : (table f (n + 2) x).submatrix Fin.castSucc Fin.succ =
      table f (n + 1) (x + 1) := by
    ext i j : 2
    simp only [submatrix_apply, table, of_apply, Fin.val_succ, Nat.cast_add,
      Fin.val_castSucc, Nat.cast_one]
    ring_nf
  have minus : (table f (n + 2) x).submatrix Fin.succ Fin.castSucc =
      table f (n + 1) (x - 1) := by
    ext i j : 2
    simp only [submatrix_apply, table, of_apply, Fin.val_succ, Nat.cast_add,
      Fin.val_castSucc, Nat.cast_one]
    ring_nf
  have sign (m : ℕ) : (-1 : ℂ) ^ (m + m) = 1 := by
    rw [pow_add, ← mul_pow]; simp
  simp only [Fin.succ_last, adjugate_fin_succ_eq_det_submatrix, Fin.val_zero, Fin.val_last,
    Fin.succAbove_zero, Fin.succAbove_last, delete_first, delete_last, plus, minus,
    sign, Nat.zero_add, Nat.add_zero, pow_zero, one_mul] at hj
  rw [mul_mul_mul_comm ((-1 : ℂ) ^ _), ← pow_add, sign, one_mul] at hj
  rw [sq, ← hj, add_sub_cancel]

private lemma det_bound (A : Matrix (Fin n) (Fin n) ℂ) {u : ℝ}
    (h : ∀ i j, ‖A i j‖ ≤ exp u) :
    ‖A.det‖ ≤ exp (n * (n + u)) := by
  rw [det_apply', mul_add]
  apply sum_bound
  · rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, exp_nat_mul]
    calc
      _ ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
      _ ≤ _ := by gcongr; linarith [add_one_le_exp (n : ℝ)]
  · intro σ _
    have sign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]
    rw [norm_mul, norm_prod, sign, one_mul]
    calc
      _ ≤ ∏ _i : Fin n, exp u :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => h _ _
      _ = _ := by simp [exp_nat_mul]

private lemma inverse_bound (A : Matrix (Fin n) (Fin n) ℂ) {u v : ℝ}
    (h : ∀ i j, ‖A i j‖ ≤ exp u) (hd : ‖A.det‖ = exp v) (i j) :
    ‖A⁻¹ i j‖ ≤ exp (-v + (n - 1) * (n - 1 + u)) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Nat.cast_succ, add_sub_cancel_right]
    apply mul_bound
    · rw [Ring.inverse_eq_inv, norm_inv, hd, exp_neg]
    · rw [adjugate_fin_succ_eq_det_submatrix, norm_mul, norm_pow, norm_neg,
        norm_one, one_pow, one_mul]
      exact det_bound _ (fun _ _ => h _ _)

end Matrices

/-!
## Weighted determinant maximum

The sequence of profiles comes from a cascade of box filters; in addition to
the manuscript's center `x` and determinant order `n`, we optimize over the
filter index `r`. We keep the order-dependent weight (with curvature compensating
the condensation loss), but simultaneously optimize the *root* score over
all orders instead of inducting. This will force the winning order to be the top one.
-/

section Maximum

/-- Log weight for the root score; `s` is a slope a little above the growth
exponent and `p` sets the polynomial loss. -/
private def logWeight (s p : ℝ) (r n : ℕ) (x : ℝ) : ℝ :=
  r + s * x + (p - n) * L x

private def score (F : ℕ → ℝ → ℂ) (s p : ℝ) (n r : ℕ) (x : ℝ) : ℝ :=
  ‖(table (F r) n x).det‖ ^ ((n : ℝ)⁻¹) / exp (logWeight s p r n x)

variable {k n r : ℕ} {s p m x : ℝ} {F : ℕ → ℝ → ℂ}

private lemma score_le (hn : 0 < n) :
    score F s p n r x ≤ exp m ↔
    ‖(table (F r) n x).det‖ ≤ exp (n * (m + logWeight s p r n x)) := by
  rw [score, div_le_iff₀ (exp_pos _),
    ← pow_le_pow_iff_left₀ (by positivity) (by positivity) hn.ne',
    rpow_inv_natCast_pow (norm_nonneg _) hn.ne', ← exp_add, ← exp_nat_mul]

private lemma score_eq (hn : 0 < n)
    (he : score F s p n r x = exp m) :
    ‖(table (F r) n x).det‖ = exp (n * (m + logWeight s p r n x)) := by
  rw [score, div_eq_iff (exp_pos _).ne'] at he
  rw [← rpow_inv_natCast_pow (norm_nonneg _) hn.ne', he,
    ← exp_add, ← exp_nat_mul]

private lemma continuous_score (hc : ∀ r, Continuous (F r)) :
    ContinuousOn (score F s p n r) (Set.Ici 0) := by
  unfold score
  refine ContinuousOn.div
    (((continuous_det_table _ (hc _) _).norm.continuousOn).rpow_const
      (fun _ _ => Or.inr (by positivity))) ?_ (fun _ _ => (exp_pos _).ne')
  unfold logWeight L
  fun_prop (disch := intro y hy; have : 0 ≤ y := hy; positivity)

private lemma fin_offset (i j : Fin n) (x : ℝ) :
    |(x + j.val - i.val) - x| ≤ n := by
  have hi : (i.val : ℝ) ≤ n := by exact_mod_cast i.isLt.le
  have hj : (j.val : ℝ) ≤ n := by exact_mod_cast j.isLt.le
  rw [abs_le]
  constructor
  · linarith [Nat.cast_nonneg (α := ℝ) j.val]
  · linarith [Nat.cast_nonneg (α := ℝ) i.val]

private lemma score_decay (hp : (k : ℝ) + 1 ≤ p) (hn : 0 < n) (hk : n ≤ k) (hx : 0 ≤ x)
    {B : ℝ} (hb : ∀ r y, ‖F r y‖ ≤ exp (B + s * y)) :
    score F s p n r x ≤ exp ((k + B + |s| * k) - r - L x) := by
  have hk' : (n : ℝ) ≤ k := by exact_mod_cast hk
  rw [score_le hn]
  have entries (i j : Fin n) : ‖F r (x + j.val - i.val)‖ ≤ exp (B + s * x + |s| * k) := by
    have cost : s * ((x + j.val - i.val) - x) ≤ |s| * k :=
      (le_abs_self _).trans (by rw [abs_mul]; gcongr; exact (fin_offset i j x).trans hk')
    exact (hb _ _).trans (exp_le_exp.mpr (by linarith only [cost]))
  refine (det_bound (table (F r) n x) entries).trans ?_
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have : L x ≤ (p - n) * L x := le_mul_of_one_le_left (L_nonneg hx) (by linarith)
  unfold logWeight
  linarith only [hk', this]

private lemma max_of_decay (g : ℕ → ℕ → ℝ → ℝ)
    (hc : ∀ n r, ContinuousOn (g n r) (Set.Ici 0)) (hk : 0 < k)
    {A x₀ : ℝ}
    (hb : ∀ n, 0 < n → n ≤ k → ∀ r x, 0 ≤ x → g n r x ≤ exp (A - r - L x))
    (hx₀ : 0 ≤ x₀) (hg₀ : 1 ≤ g 1 0 x₀) :
    ∃ n r x, 0 < n ∧ n ≤ k ∧ 0 ≤ x ∧
      ∀ m, 0 < m → m ≤ k → ∀ r' y, 0 ≤ y → g m r' y ≤ g n r x := by
  -- Take the maximum on the compact range containing all values ≥ 1
  have ex (n r : ℕ) :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (exp_pos A).le)
      ((hc n r).mono Set.Icc_subset_Ici_self)
  choose t ht htmax using ex
  let S := Finset.Icc 1 k ×ˢ Finset.Iic ⌈A⌉₊
  have hS : S.Nonempty := ⟨(1, 0), by simpa [S] using (show 1 ≤ k from hk)⟩
  obtain ⟨⟨n, r⟩, hnr, hmax⟩ :=
    S.exists_max_image (fun z => g z.1 z.2 (t z.1 z.2)) hS
  simp only [S, Finset.mem_product, Finset.mem_Icc, Finset.mem_Iic] at hnr
  refine ⟨n, r, t n r, hnr.1.1, hnr.1.2, (ht n r).1, ?_⟩
  have upper (m) (hm : 0 < m) (hmk : m ≤ k) (r') (y) (hy : 0 ≤ y)
      (hg : 1 ≤ g m r' y) : g m r' y ≤ g n r (t n r) := by
    have e := one_le_exp_iff.mp (hg.trans (hb m hm hmk r' y hy))
    have hr : (r' : ℝ) ≤ A := by linarith [L_nonneg hy]
    have hr' : r' ≤ ⌈A⌉₊ := by exact_mod_cast hr.trans (Nat.le_ceil A)
    have y₁ : L y ≤ A := by linarith [Nat.cast_nonneg (α := ℝ) r']
    have y₂ := exp_le_exp.mpr y₁
    rw [exp_L hy] at y₂
    refine (htmax m r' ⟨hy, by linarith⟩).trans (hmax (m, r') ?_)
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hm, hmk⟩, Finset.mem_Iic.mpr hr'⟩
  intro m hm hmk r' y hy
  rcases le_total 1 (g m r' y) with h | h
  · exact upper _ hm hmk r' y hy h
  · exact (h.trans hg₀).trans (upper 1 Nat.one_pos hk 0 x₀ hx₀ hg₀)

/-- Witness that a root-score maximum is attained at order `n`, filter `r`,
center `T`, with value `exp m`. -/
private structure Winner (F : ℕ → ℝ → ℂ) (k : ℕ) (s p : ℝ) where
  n : ℕ
  r : ℕ
  T : ℝ
  m : ℝ
  pos : 0 < n
  le : n ≤ k
  nonneg : 0 ≤ T
  bound (N) (hN : N ≤ k) (R x) (hx : 0 ≤ x) :
    ‖(table (F R) N x).det‖ ≤ exp (N * (m + logWeight s p R N x))
  hit :
    ‖(table (F r) n T).det‖ = exp (n * (m + logWeight s p r n T))

private lemma exists_winner (hc : ∀ r, Continuous (F r)) (hk : 0 < k)
    (hp : (k : ℝ) + 1 ≤ p)
    (hb : ∃ B : ℝ, ∀ r y, ‖F r y‖ ≤ exp (B + s * y))
    (hx : 0 ≤ x) (hm : 0 ≤ m)
    (h : exp (m + (s * x + (p - 1) * L x)) < ‖F 0 x‖) :
    ∃ w : Winner F k s p, m ≤ w.m := by
  have h₁ : exp m < score F s p 1 0 x := by
    rw [← not_le, score_le Nat.one_pos, det_table_one, logWeight]
    simpa [not_le] using h
  obtain ⟨B, hB⟩ := hb
  obtain ⟨n, r, T, hn, hnk, hT, hmax⟩ :=
    max_of_decay (score F s p) (fun _ _ => continuous_score hc) hk
      (fun _ hn hnk _ _ hy => score_decay hp hn hnk hy hB) hx ((one_le_exp hm).trans h₁.le)
  have strong := h₁.le.trans (hmax 1 Nat.one_pos hk 0 x hx)
  have logeq := exp_log ((exp_pos m).trans_le strong)
  refine ⟨⟨n, r, T, _, hn, hnk, hT, ?_, score_eq hn logeq.symm⟩,
    exp_le_exp.mp (strong.trans logeq.ge)⟩
  intro N hN R y hy
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · simp
  rw [← score_le hpos, logeq]
  exact hmax _ hpos hN R y hy

/-!
## Why the winning order is the top one
-/

private lemma curvature (hx : 1 ≤ x) :
    exp (L (x + 1) + L (x - 1)) + 1 = exp (2 * L x) := by
  rw [exp_add, two_mul, exp_add, exp_L (by linarith), exp_L (by linarith),
    exp_L (by linarith)]
  ring

private lemma gap {b : ℝ} (hb : 1 < b) (hx : 1 ≤ x) (a : ℝ) :
    exp (2 * a + b * (L (x + 1) + L (x - 1) - 2 * L x)) + exp (2 * a - 2 * L x)
    < exp a ^ 2 := by
  have neg : L (x + 1) + L (x - 1) - 2 * L x < 0 := by
    rw [sub_neg, ← exp_lt_exp, ← curvature hx]
    exact lt_add_one _
  calc
    _ < exp ((2 * a - 2 * L x) + (L (x + 1) + L (x - 1))) + exp (2 * a - 2 * L x) := by
      have h := mul_lt_mul_of_neg_right hb neg
      exact add_lt_add_left (exp_lt_exp.mpr (by linarith only [h])) _
    _ = _ := by
      rw [exp_add (2 * a - _)]
      rw [← mul_add_one, curvature hx, ← exp_add, sub_add_cancel, two_mul, exp_add, sq]

private lemma strict_bound (hx : 1 ≤ x) (hp : (n : ℝ) + 2 < p) :
    let d := fun (N : ℕ) y => (N : ℝ) * (m + logWeight s p r N y)
    exp (d (n + 1) (x + 1) + d (n + 1) (x - 1)) +
      exp (d (n + 2) x + d n x) < exp (d (n + 1) x) ^ 2 := by
  intro d
  have hb : 1 < ((n : ℝ) + 1) * (p - (n + 1)) := by
    exact one_lt_mul_of_le_of_lt (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
  have horiz :
      d (n + 1) (x + 1) + d (n + 1) (x - 1) =
        2 * d (n + 1) x + ((n : ℝ) + 1) * (p - (n + 1)) * (L (x + 1) + L (x - 1) - 2 * L x) := by
    unfold d logWeight
    push_cast
    ring
  have vert : d (n + 2) x + d n x = 2 * d (n + 1) x - 2 * L x := by
    unfold d logWeight
    push_cast
    ring
  rw [horiz, vert]
  exact gap hb hx _

/-- At an interior center, Desnanot--Jacobi forces the winner to have full order:
the horizontal product has a gap by log concavity, and the vertical product
is bounded by what could fit in a strictly smaller gap. -/
private lemma Winner.full (w : Winner F k s p) (hp : (k : ℝ) + 1 ≤ p) (hT : 1 ≤ w.T) :
    w.n = k := by
  rcases w.le.eq_or_lt with e | hlt
  · exact e
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero w.pos.ne'
  rw [hn] at hlt
  have hp' : (n : ℝ) + 2 < p := by
    have : (n : ℝ) + 2 ≤ k := by exact_mod_cast (show n + 2 ≤ k from hlt)
    linarith
  have hit := w.hit
  rw [hn] at hit
  have nonzero : (table (F w.r) (n + 1) w.T).det ≠ 0 :=
    norm_pos_iff.mp (hit.symm ▸ exp_pos _)
  exfalso
  apply (strict_bound (s := s) (m := w.m) (r := w.r) hT hp').not_ge
  rw [← hit, ← norm_pow, condensation _ _ _ nonzero]
  refine (norm_add_le _ _).trans ?_
  exact add_le_add
    (mul_bound (w.bound _ hlt.le _ _ (by linarith)) (w.bound _ hlt.le _ _ (by linarith)))
    (mul_bound (w.bound _ hlt _ _ w.nonneg) (w.bound _ (by omega) _ _ w.nonneg))

end Maximum

/-!
## Selecting a scale of independent translates

At a determinant-score winner:
* a crude estimate forces the center large, bounds the filter index by
  that center and controls the frequency cost (in log terms: below
  half the center);
* order must be full by condensation;
* comparison with all order-one determinants bounds the entries and
  next-filter entries on an entire neighborhood.
-/

section Selection

/-- Window of independent translates at `T`, with log size parameter `U`. -/
private structure Window (β : ℝ) (l : ℝ → ℝ) (F : ℝ → ℕ → ℝ → ℂ)
    (k : ℕ) (P t : ℝ) (r : ℕ) (T U : ℝ) : Prop where
  index : r + 2 ≤ exp (L T)
  count : k ≤ exp (L T)
  cost : l t + P * L T ≤ T / 2
  strong : β * T + l t + P * L T ≤ U
  hit : ‖(table (F t r) k T).det‖ = exp (k * (U - ((k : ℝ) - 1) * L T))
  near {x : ℝ} (hx : |x - T| ≤ k + 2) {R : ℕ} (hR : R ≤ r + 1) :
    ‖F t R x‖ ≤ exp (U + L T)

variable {β p P : ℝ} {l : ℝ → ℝ} {F : ℝ → ℕ → ℝ → ℂ} {k : ℕ}

/-- Force the maximum high with the failure at order 1, taking a small
exponential loss for the weak bound to apply. -/
private lemma high_winner (H : Problem β l F) (hk : 0 < k)
    (hp : (k : ℝ) + 1 ≤ p) {A : ℝ} (hA : 0 ≤ A) :
    ∃ t s, β < s ∧ |s| ≤ |β| + 1 ∧
      ∃ w : Winner (F t) k s p, A + l t ≤ w.m := by
  obtain ⟨t, x, hx, h⟩ := H.fail (p - 1) (A + 1)
  let η := (1 + x)⁻¹
  have hη : 0 < η := by unfold η; positivity
  have small : η * (1 + x) = 1 := inv_mul_cancel₀ (by positivity)
  have hs : β < β + η := lt_add_of_pos_right _ hη
  refine ⟨t, β + η, hs, (abs_add_le _ _).trans ?_, ?_⟩
  · rw [abs_of_pos hη]
    linarith only [small, mul_nonneg hη.le hx]
  · apply exists_winner (H.continuous t) hk hp (H.weak t _ hs) hx
      (add_nonneg hA (H.cost t))
    exact lt_of_le_of_lt (exp_le_exp.mpr (by linarith only [small, hη])) h

private lemma near_winner {s t : ℝ} (w : Winner (F t) k s p)
    (hp : 1 ≤ p) {M : ℝ} (hs : |s| ≤ M)
    (hT : k + 2 ≤ w.T)
    (hL : 1 + M * (k + 2) + (p - 1) * (log 2) ≤ L w.T)
    {x : ℝ} (hx : |x - w.T| ≤ k + 2) {R : ℕ} (hR : R ≤ w.r + 1) :
    ‖F t R x‖ ≤ exp (w.m + logWeight s p w.r 1 w.T + L w.T) := by
  have h₀ : 0 ≤ x := by linarith only [hT, (abs_le.mp hx).1]
  have logx : L x ≤ L w.T + log 2 := by
    unfold L
    rw [← log_mul (by linarith only [w.nonneg]) (by norm_num)]
    exact log_le_log (by positivity) (by linarith only [hT, (abs_le.mp hx).2])
  have sx : s * (x - w.T) ≤ M * (k + 2) := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul hs hx (abs_nonneg _) ((abs_nonneg _).trans hs)
  have b := w.bound 1 (w.pos.trans_le w.le) R x h₀
  rw [det_table_one, Nat.cast_one, one_mul] at b
  apply b.trans
  rw [exp_le_exp]
  unfold logWeight
  rw [Nat.cast_one]
  have : (R : ℝ) ≤ w.r + 1 := by exact_mod_cast hR
  linarith only [this, hL, sx, mul_le_mul_of_nonneg_left logx (sub_nonneg.mpr hp)]

/-- Windows of arbitrary polynomial strength and arbitrarily large center. -/
private theorem Problem.window (H : Problem β l F) (hk : 0 < k)
    (hP : 0 ≤ P) (D : ℝ) :
    ∃ t r T U, D ≤ T ∧ D ≤ L T ∧ Window β l F k P t r T U := by
  -- We'll require T ≥ D' so that the neighboring cost fits within L T.
  let p := (k : ℝ) + P + 1
  let M := |β| + 1
  let d := max D (1 + M * (k + 2) + (p - 1) * log 2)
  let D' := max (exp d) ((k : ℝ) + 2)
  obtain ⟨B, hB⟩ := H.crude k
  let A := max 0 (k + B + D')
  have hA : 0 ≤ A := le_max_left ..
  have hp : k + 1 ≤ p := by unfold p; linarith only [hP]
  obtain ⟨t, s, hs, habs, w, hm⟩ := high_winner H hk hp hA
  have hk' := Nat.cast_nonneg (α := ℝ) k
  have hL := L_nonneg w.nonneg
  have hsT := mul_le_mul_of_nonneg_right hs.le w.nonneg
  -- Crude estimate on the determinant gives the budget
  have budget : D' + w.r + l t + P * L w.T ≤ w.T / 2 := by
    have hn : (w.n : ℝ) ≤ k := by exact_mod_cast w.le
    have e := det_bound (table (F t w.r) w.n w.T)
      (fun i j => hB _ _ _ _ w.nonneg ((fin_offset i j w.T).trans hn))
    rw [w.hit, exp_le_exp] at e
    have root := le_of_mul_le_mul_left e (by exact_mod_cast w.pos)
    unfold logWeight at root
    have hPl : (P + 1) * L w.T ≤ (p - w.n) * L w.T :=
      mul_le_mul_of_nonneg_right (by unfold p; linarith only [hn]) hL
    have : k + B + D' ≤ A := le_max_right ..
    linarith only [this, hn, hm, hPl, root, hsT]
  have hr := Nat.cast_nonneg (α := ℝ) w.r
  have hT : D' ≤ w.T := by
    linarith only [budget, hr, H.cost t, mul_nonneg hP hL, w.nonneg]
  obtain ⟨hd, hkT⟩ := max_le_iff.mp hT
  have D₀ : k + 2 ≤ D' := le_max_right ..
  have dl : d ≤ L w.T := by rw [← exp_le_exp, exp_L w.nonneg]; linarith only [hd]
  -- Claim now follows from the budget, full order, and neighboring cost estimate
  refine ⟨t, w.r, w.T, w.m + logWeight s p w.r 1 w.T, ?_, (le_max_left ..).trans dl,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (le_max_left ..).trans (by linarith only [add_one_le_exp d, hd] : d ≤ w.T)
  · rw [exp_L w.nonneg]
    linarith only [budget, hk', D₀, H.cost t, mul_nonneg hP hL, w.nonneg]
  · rw [exp_L w.nonneg]
    linarith only [hkT]
  · linarith only [hr, D₀, hk', budget]
  · unfold logWeight
    rw [Nat.cast_one]
    have : P ≤ p - 1 := by unfold p; linarith only [hk']
    linarith only [hA, hm, hr, hsT, mul_le_mul_of_nonneg_right this hL]
  · have hit := w.hit
    rw [w.full hp (by linarith only [hk', hkT])] at hit
    rw [hit]
    unfold logWeight
    rw [Nat.cast_one]
    ring_nf
  · intro x hx R hR
    exact near_winner w (by linarith only [hp, hk']) habs hkT ((le_max_right ..).trans dl) hx hR

end Selection

/-!
## Stable interpolation

The winner's determinant has the lower bound needed for inversion with
polynomial loss; with the local upper bound we can interpolate stably
under small changes of centers.
-/

section Stable

variable {β : ℝ} {l : ℝ → ℝ} {F : ℝ → ℕ → ℝ → ℂ}
  {k : ℕ} {P t : ℝ} {r : ℕ} {T U q : ℝ}

private lemma Window.inverse (w : Window β l F k P t r T U)
    (hL : ((k : ℝ) - 1) ^ 2 ≤ L T) (i j) :
    ‖(table (F t r) k T)⁻¹ i j‖ ≤ exp (-U + k ^ 2 * L T) := by
  have e (i j) : ‖table (F t r) k T i j‖ ≤ exp (U + L T) :=
    w.near ((fin_offset _ _ _).trans (le_add_of_nonneg_right (by norm_num))) (Nat.le_succ _)
  refine (inverse_bound _ e w.hit i j).trans ?_
  rw [exp_le_exp]
  linarith only [hL]

private lemma Window.move (w : Window β l F k P t r T U)
    (H : Problem β l F) (hq : 0 ≤ q)
    (a i : Fin k) (u : ℝ) (hu : |u - i.val| ≤ exp (-4 * q)) :
    ‖F t r (T + a.val - u) - F t r (T + a.val - i.val)‖ ≤
    exp (U + 3 * L T - 4 * q) := by
  have dist : |(T + a.val - u) - (T + a.val - i.val)| ≤ exp (-4 * q) := by
    rwa [sub_sub_sub_cancel_left, abs_sub_comm]
  have next (z) (hz : |z - (T + a.val - i.val)| ≤ 2) :
      ‖F t (r + 1) z‖ ≤ exp (U + L T) := by
    apply w.near _ le_rfl
    rw [add_comm]
    exact (abs_sub_le z _ T).trans (add_le_add hz (fin_offset i a T))
  calc
    _ ≤ (r + 2 : ℝ) ^ 2 * exp (U + L T) * |(T + a.val - u) - (T + a.val - i.val)| :=
      H.regular _ _ _ _ (dist.trans (exp_le_one_iff.mpr (by linarith))) _ next
    _ ≤ exp (L T) ^ 2 * exp (U + L T) * exp (-4 * q) := by
      gcongr
      exact w.index
    _ = _ := by rw [sq, ← exp_add, ← exp_add, ← exp_add]; ring_nf

private lemma Window.peak (w : Window β l F k P t r T U)
    (H : Problem β l F) (hq : 0 ≤ q)
    (hL : ((k : ℝ) - 1) ^ 2 ≤ L T)
    (hq' : ((k : ℝ) ^ 2 + 4) * L T ≤ q)
    (i j : Fin k) (u : ℝ) (hu : |u - i.val| ≤ exp (-4 * q)) :
    ‖(∑ a, F t r (T + a.val - u) * (table (F t r) k T)⁻¹ a j) -
      if i = j then 1 else 0‖ ≤ exp (-2 * q) := by
  let A := table (F t r) k T
  have hA : IsUnit A.det := isUnit_iff_ne_zero.mpr
    (norm_pos_iff.mp (by unfold A; rw [w.hit]; exact exp_pos _))
  have row : ∑ a, A i a * A⁻¹ a j = if i = j then 1 else 0 := by
    rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv A hA, Matrix.one_apply]
  rw [← row, ← Finset.sum_sub_distrib]
  have item (a : Fin k) :
      ‖F t r (T + a.val - u) * A⁻¹ a j - A i a * A⁻¹ a j‖ ≤
      exp ((U + 3 * L T - 4 * q) + (-U + k ^ 2 * L T)) := by
    rw [← sub_mul]
    exact mul_bound (w.move H hq a i u hu) (w.inverse hL a j)
  exact (sum_fin_bound w.count item).trans (exp_le_exp.mpr (by linarith only [hq', hq]))

/-- Extract stable interpolation with arbitrarily strong parameters.
Take `q = Q * L T` large enough to absorb the polynomial losses in the
interpolation estimate. In turn absorb the desired powers of `exp q` by
asking for a sufficiently strong window. -/
public theorem Problem.interpolation (H : Problem β l F) (hk : 0 < k)
    {C : ℝ} (hC : 2 ≤ C) (D : ℝ) :
    ∃ w : Interpolation β l F k C, D ≤ w.T ∧ D ≤ w.q := by
  let Q := max C ((k : ℝ) ^ 2 + 4)
  have hCQ : C ≤ Q := le_max_left ..
  have hC' : 1 ≤ C := by linarith
  have hQ' := hC'.trans hCQ
  have hQ := zero_le_one.trans hQ'
  obtain ⟨t, r, T, U, hT, hL, w⟩ := H.window hk (P := (110 + C) * Q)
    (mul_nonneg (by linarith) hQ) (max (max D 1) (((k : ℝ) - 1) ^ 2))
  rw [max_le_iff, max_le_iff] at hT hL
  have hl := zero_le_one.trans hL.1.2
  have hq := mul_nonneg hQ hl
  have hq' : ((k : ℝ) ^ 2 + 4) * L T ≤ Q * L T :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hl
  have slack : Q * L T ≤ C * (Q * L T) := le_mul_of_one_le_left hq hC'
  refine ⟨⟨t, r, T, Q * L T, (fun i j => (table (F t r) k T)⁻¹ i j), ?_, ?_, ?_, ?_,
    w.peak H hq hL.2 hq'⟩, hT.1.1, hL.1.1.trans (le_mul_of_one_le_left hl hQ')⟩
  · refine mul_le_mul hCQ ?_ (log_nonneg hT.1.2) hQ
    exact log_le_log (zero_lt_one.trans_le hT.1.2) (le_add_of_nonneg_left zero_le_one)
  · linarith only [w.cost, H.cost t, hq, hT.1.2]
  · linarith only [w.cost, hq, slack]
  · intro i j
    exact (w.inverse hL.2 i j).trans
      (exp_le_exp.mpr (by linarith only [w.strong, hl, hq', slack]))

end Stable

end OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Peaks
