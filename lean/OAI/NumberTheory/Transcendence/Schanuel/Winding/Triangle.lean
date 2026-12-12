module

public import OAI.NumberTheory.Transcendence.Schanuel.Winding.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.Window.Coordinates
public import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Analytic triangular decomposition

For complex holomorphic matrix samples in mode coordinates, the usual
negative-power diagonal rescaling extends holomorphically across zero,
at which it gives a lower-triangular Toeplitz matrix. The remaining terms
have degree at least the number of samples.

This is the linear algebra for the two-radii comparison (§K4.3 of Schanuel).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Winding

open Matrix Window Metric
open scoped Kronecker

variable {n : ℕ} {X Y : Type}

def tail (k : ℕ) (f : ℂ → ℂ) : ℂ → ℂ :=
  (Function.swap dslope 0)^[k] f

lemma tail_succ (k) (f : ℂ → ℂ) :
    tail (k+1) f = dslope (tail k f) 0 :=
  Function.iterate_succ_apply' ..

lemma tail_hol {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f (ball 0 1)) (k) :
    DiffContOnCl ℂ (tail k f) (ball 0 1) := by
  induction k with
  | zero => exact hf
  | succ k h =>
    have h0 := ball_mem_nhds (0 : ℂ) zero_lt_one
    rw [tail_succ]
    exact ⟨(Complex.differentiableOn_dslope h0).mpr h.1,
      (continuousOn_dslope (Filter.mem_of_superset h0 subset_closure)).mpr
        ⟨h.2, h.1.differentiableAt h0⟩⟩

lemma tail_sum (f : ℂ → ℂ) (z) (k) :
    f z = (∑ q ∈ Finset.range k, tail q f 0 * z^q) + z^k * tail k f z := by
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, one_mul]
    rfl
  | succ k h =>
    have h' := sub_smul_dslope (tail k f) 0 z
    rw [h, Finset.sum_range_succ, tail_succ, pow_succ]
    rw [sub_zero, smul_eq_mul] at h'
    rw [mul_assoc, h']
    ring

def restMat (f : ℂ → ℂ) (z : ℂ) (n k : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  dft n * diagonal (fun i => (sample i : ℂ)^k * tail k f (z * sample i)) * (dft n)ᴴ

private lemma rest_split (f : ℂ → ℂ) (z : ℂ) (n k : ℕ) :
    dft n * diagonal (fun i => f (z * sample i)) * (dft n)ᴴ =
    (∑ q ∈ Finset.range k,
      (tail q f 0 * z ^ q) •
        (dft n * diagonal (fun i => (sample i : ℂ)^q) * (dft n)ᴴ)) +
      z^k • restMat f z n k := by
  simp_rw [restMat, ← Matrix.smul_mul _ _ (dft n)ᴴ, ← Matrix.mul_smul, ← Finset.sum_mul,
    ← Finset.mul_sum, ← Matrix.add_mul, ← Matrix.mul_add]
  congr 2
  ext i j
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases e : i = j
  · subst j
    simp only [diagonal_apply_eq]
    nth_rw 1 [tail_sum f _ k]
    simp_rw [mul_pow, mul_assoc]
  · simp [e]

private lemma rest_alias (f : ℂ → ℂ) (z : ℂ) (i j : Fin n) :
    (dft n * diagonal (fun l : Fin n => f (z * sample l)) * (dft n)ᴴ) i j =
    (if j.val ≤ i.val then tail (i.val - j.val) f 0 * z ^ (i.val - j.val) else 0) +
      z ^ (n + i.val - j.val) * restMat f z n (n + i.val - j.val) i j := by
  let : NeZero n := ⟨i.pos.ne'⟩
  rw [rest_split _ _ n (n + i.val - j.val)]
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    dft_mul_diag_pow_mul_conjTranspose, of_apply, add_left_inj]
  have unique (q : ℕ) (hq : q ∈ Finset.range (n + i.val - j.val))
      (h : i - (Fin.ofNat n q) = j) : i.val = j.val + q := by
    rw [Finset.mem_range] at hq
    rw [sub_eq_iff_eq_add, Fin.ext_iff, Fin.val_add, Fin.val_ofNat,
      Nat.add_mod_mod] at h
    by_cases h' : j.val + q < n
    · rwa [Nat.mod_eq_of_lt h'] at h
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega
  split
  next h =>
    rw [Finset.sum_eq_single_of_mem (i.val - j.val) (Finset.mem_range.mpr (by omega))]
    · rw [ite_eq_left, mul_one]
      rw [sub_eq_iff_eq_add, Fin.ext_iff, Fin.val_add, Fin.val_ofNat,
        Nat.add_mod_mod, Nat.add_sub_of_le h, Nat.mod_eq_of_lt i.isLt]
    · intro q hq hne
      rw [ite_eq_right, mul_zero]
      intro e
      have := unique q hq e
      omega
  next h =>
    apply Finset.sum_eq_zero
    intro q hq
    rw [ite_eq_right, mul_zero]
    intro e
    have := unique q hq e
    omega

private lemma rest_hol {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f (ball 0 1)) (i j : Fin n) (k : ℕ) :
    DiffContOnCl ℂ (fun z => restMat f z n k i j) (ball 0 1) := by
  have hf' (l : Fin n) : DiffContOnCl ℂ (fun z : ℂ => tail k f (z * sample l)) (ball 0 1) :=
    (tail_hol hf k).comp (g := fun z : ℂ => z * sample l)
      ⟨by fun_prop, by fun_prop⟩ (fun z hz => by simpa using hz)
  simp_rw [restMat, Matrix.mul_apply (N := (dft n)ᴴ), Matrix.mul_diagonal]
  constructor
  · have h := fun l => (hf' l).1
    fun_prop
  · have h := fun l => (hf' l).2
    fun_prop

/-- The mode roll-up on circles of holomorphic samples. -/
def bank [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (J : ℂ → Matrix X Y ℂ) (n : ℕ) (z : ℂ) :
    Matrix (Fin n × X) (Fin n × Y) ℂ :=
  Winding.spin n fun j => J (z * sample j)

variable (J : ℂ → Matrix X Y ℂ)

/-- The triangular part. -/
def triangle (n : ℕ) (z : ℂ) : Matrix (Fin n × X) (Fin n × Y) ℂ :=
  Matrix.of fun i j => if j.1.val ≤ i.1.val then
    tail (i.1.val - j.1.val) (fun w => J w i.2 j.2) 0 * z ^ (i.1.val - j.1.val) else 0

lemma triangle_apply (z : ℂ) (i : Fin n × X) (j) :
    triangle J n z i j = if j.1.val ≤ i.1.val then
      tail (i.1.val - j.1.val) (fun w => J w i.2 j.2) 0 * z ^ (i.1.val - j.1.val) else 0 := rfl

/-- The wrapped tail. -/
def spill (n : ℕ) (z : ℂ) : Matrix (Fin n × X) (Fin n × Y) ℂ :=
  Matrix.of fun i j =>
    restMat (fun w => J w i.2 j.2) z n (n + i.1.val - j.1.val) i.1 j.1

/-- Holomorphic extension of the diagonally corrected bank. -/
def core (n : ℕ) (z : ℂ) :=
  triangle J n 1 + z ^ n • spill J n z

lemma triangle_zero : triangle J n 0 = 1 ⊗ₖ J 0 := by
  ext ⟨i, x⟩ ⟨j, y⟩
  simp only [triangle_apply, kroneckerMap_apply, one_apply]
  by_cases h : i = j
  · subst j
    simp only [le_refl, ite_true, tsub_self, pow_zero, one_mul, mul_one]
    rfl
  · rw [ite_eq_right h, zero_mul]
    split
    · rw [zero_pow (by omega), mul_zero]
    rfl

lemma core_zero [NeZero n] : core J n 0 = triangle J n 1 := by
  simp [core, NeZero.ne n]

lemma triangle_hol (i j) :
    DiffContOnCl ℂ (fun z => triangle J n z i j) (ball 0 1) := by
  unfold triangle
  simp only [of_apply]
  split <;> exact ⟨by fun_prop, by fun_prop⟩

lemma spill_hol (h : ∀ x y, DiffContOnCl ℂ (fun z => J z x y) (ball 0 1)) (i j) :
    DiffContOnCl ℂ (fun z => spill J n z i j) (ball 0 1) :=
  rest_hol (h ..) _ _ _

lemma core_hol (h : ∀ x y, DiffContOnCl ℂ (fun z => J z x y) (ball 0 1)) (i j) :
    DiffContOnCl ℂ (fun z => core J n z i j) (ball 0 1) := by
  simp only [core, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rcases spill_hol J h i j with ⟨h₁, h₂⟩
  exact ⟨by fun_prop, by fun_prop⟩

/-- Mode scale and complementary mode scale. -/
def twist (n : ℕ) (z : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  diagonal fun i => z ^ i.val

def curl (n : ℕ) (z : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  diagonal fun i => z ^ (n - i.val)

lemma twist_one (n) : twist n 1 = 1 := by
  ext i j
  simp [twist, diagonal_apply, one_apply]

lemma twist_mul (n) (z w) : twist n z * twist n w = twist n (z*w) := by
  simp [twist, mul_pow]

lemma curl_mul_twist (z : ℂ) :
    curl n z * twist n z = z ^ n • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext i j
  simp [curl, twist, diagonal_apply, one_apply, ← pow_add]
  split
  · subst j
    rw [Nat.sub_add_cancel i.isLt.le]
  · rfl

lemma diagonal_kronecker_one [DecidableEq X] [DecidableEq Y] (a : X → ℂ) :
    diagonal a ⊗ₖ (1 : Matrix Y Y ℂ) = diagonal (fun p => a p.1) := by
  simpa using diagonal_kronecker_diagonal a (fun _ : Y => 1)

section
variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

lemma triangle_twist (z : ℂ) :
    triangle J n z * (twist n z ⊗ₖ 1) = (twist n z ⊗ₖ 1) * triangle J n 1 := by
  ext i j
  simp only [twist, diagonal_kronecker_one, Matrix.mul_diagonal, Matrix.diagonal_mul,
    triangle_apply, one_pow, mul_one]
  split
  · next h => rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h, mul_comm]
  simp

lemma bank_eq (z : ℂ) :
    bank J n z = triangle J n z +
      ((twist n z ⊗ₖ 1) * spill J n z * (curl n z ⊗ₖ 1)) := by
  ext i j
  simp only [bank, spin_apply, Matrix.add_apply, twist, curl, diagonal_kronecker_one,
    Matrix.mul_diagonal, Matrix.diagonal_mul, triangle_apply, spill, of_apply]
  rw [rest_alias (fun w => J w i.2 j.2), show n + i.1.val - j.1.val = i.1.val + (n - j.1.val) by omega,
    pow_add]
  ring

lemma bank_twist (z : ℂ) :
    bank J n z * (twist n z ⊗ₖ 1) = (twist n z ⊗ₖ 1) * core J n z := by
  rw [bank_eq, Matrix.add_mul, triangle_twist, core, Matrix.mul_add, Matrix.mul_assoc,
    ← mul_kronecker_mul, curl_mul_twist, smul_kronecker, Matrix.mul_one, one_kronecker_one,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]

lemma core_eq (z : ℂ) (hz : z ≠ 0) :
    core J n z = (twist n z⁻¹ ⊗ₖ 1) * (bank J n z * (twist n z ⊗ₖ 1)) := by
  rw [bank_twist, ← Matrix.mul_assoc, ← mul_kronecker_mul, twist_mul, inv_mul_cancel₀ hz,
    twist_one, Matrix.mul_one, one_kronecker_one, Matrix.one_mul]

end

open scoped Matrix.Norms.L2Operator

lemma norm_twist_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖twist n z‖ ≤ 1 := by
  rw [twist, l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg z) hz

lemma norm_twist_le_exp {z : ℂ} {u : ℝ} (hz : ‖z‖ = Real.exp u) (hu : 0 ≤ u) :
    ‖twist n z‖ ≤ Real.exp (n*u) := by
  rw [twist, l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (Real.exp_nonneg _)).mpr
  intro i
  rw [norm_pow, hz, ← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr <| mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt.le) hu

variable {P : ℕ} (p : Fin P) (m : ℕ)

/-- Window inclusion. -/
def into : Matrix (Fin (P*m)) (Fin m) ℂ := (rd (port p m))ᴴ

lemma norm_into : ‖into p m‖ ≤ 1 := by
  rw [into, l2_opNorm_conjTranspose]
  exact (l2_opNorm_submatrix_le (port_inj p m) Function.injective_id (1 : Matrix _ _ ℂ)).trans
    l2_opNorm_one_le

lemma norm_curl_into {z : ℂ} {u : ℝ} (hz : ‖z‖ = Real.exp (-u)) (hu : 0 ≤ u) :
    ‖curl (P*m) z * into p m‖ ≤ Real.exp (-((P - (p.val:ℝ) - 1) * m * u)) := by
  rw [curl, into, diagonal_rd_adj]
  apply (l2_opNorm_mul ..).trans
  apply (mul_le_of_le_one_left (norm_nonneg _) (norm_into p m)).trans
  rw [l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (Real.exp_nonneg _)).mpr
  intro i
  rw [Function.comp_apply, norm_pow, hz, ← Real.exp_nat_mul, Real.exp_le_exp,
    Nat.cast_sub (port p m i).isLt.le, val_port]
  push_cast
  have h : (i.val:ℝ) ≤ m := by exact_mod_cast i.isLt.le
  linarith only [mul_le_mul_of_nonneg_right h hu]

section
variable [DecidableEq Y]

lemma into_kronecker :
    into p m ⊗ₖ (1 : Matrix Y Y ℂ) = (rd (Prod.map (port p m) (id : Y → Y)))ᴴ := by
  rw [into, ← rd_tensor, conjTranspose_kronecker, conjTranspose_one]

variable [Fintype Y]

lemma triangle_into_prior (z : ℂ) (i : Fin (P*m)) (x) (j) (hi : i.val < p.val*m) :
    (triangle J (P*m) z * (into p m ⊗ₖ (1 : Matrix Y Y ℂ))) (i, x) j = 0 := by
  rw [into_kronecker, mul_rd_adj, triangle_apply, ite_eq_right]
  simp only [Prod.map_fst, val_port]
  omega

lemma triangle_into (z : ℂ) :
    (triangle J (P*m) z * (into p m ⊗ₖ 1)).submatrix (Prod.map (port p m) id) id =
      triangle J m z := by
  ext i j
  rw [submatrix_apply, id_eq, into_kronecker, mul_rd_adj, triangle_apply, triangle_apply]
  simp [Nat.add_sub_add_left]

lemma triangle_into_eq [Fintype X] [DecidableEq X] (z : ℂ) :
    triangle J (P*m) z * (into p m ⊗ₖ (1 : Matrix Y Y ℂ)) =
      bank J (P*m) z * (into p m ⊗ₖ 1) -
        (twist (P*m) z ⊗ₖ 1) * (spill J (P*m) z * ((curl (P*m) z * into p m) ⊗ₖ 1)) := by
  rw [bank_eq, Matrix.add_mul, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one,
    Matrix.mul_assoc, add_sub_cancel_right]

end

end OAI.NumberTheory.Transcendence.Schanuel.Winding
