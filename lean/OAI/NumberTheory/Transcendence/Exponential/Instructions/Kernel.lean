module

public import OAI.NumberTheory.Transcendence.MatrixApprox.Basic
import OAI.NumberTheory.Transcendence.MatrixApprox.Taylor
public import OAI.NumberTheory.Transcendence.Shared.JetMat
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Arithmetic changes of island

Exponential-jet instruction following paper 4 §18. Our isles will be consecutive
within a slot, with slots spaced very far apart; we arrange that even at infinity
the *pure* kernel is exponentially close to the identity. No mod-2 argument needed.

After twisting the instruction by actual exponentials, its difference from the pure
kernel comes from integrating a rank-one path. Taylor truncation thus gives very high
precision up to small rank.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Instructions.Kernel

open Matrix MatrixApprox
open Real (exp log)

/-! ### Pascal normalization -/

def pascal (P : ℕ) : Matrix (Fin P) (Fin P) ℤ :=
  Matrix.of fun i j => (P + i.val + j.val).choose j.val

def tailTr (P : ℕ) (a : ℤ) : Matrix (Fin P) (Fin P) ℤ :=
  (translateMat (P + P) (P + P) a).submatrix (Fin.natAdd P) (Fin.natAdd P)

def pascalInv (P : ℕ) : Matrix (Fin P) (Fin P) ℤ :=
  tailTr P (-1) * (translateMat P P (-1))ᵀ

theorem tail_mul (P : ℕ) : tailTr P (-1) * tailTr P 1 = 1 := by
  have hh : translateMat (P + P) (P + P) (-1 : ℤ) * translateMat _ (P + P) 1 = 1 := by
    rw [translateMat_mul le_rfl, neg_add_cancel, translateMat_zero]
  ext i j
  have h := congrFun (congrFun hh (Fin.natAdd P i)) (Fin.natAdd P j)
  rw [Matrix.mul_apply, Fin.sum_univ_add, Finset.sum_eq_zero, zero_add] at h
  · simpa [Matrix.mul_apply, tailTr, Matrix.one_apply, Fin.ext_iff] using h
  · intro k _
    rw [translateMat_apply, Nat.choose_eq_zero_of_lt]
    · simp
    · simp; omega

theorem pascal_factor (P : ℕ) :
    pascal P = (translateMat P P 1)ᵀ * tailTr P 1 := by
  ext i j
  simp only [pascal, of_apply, Matrix.mul_apply, transpose_apply, tailTr, submatrix_apply,
    translateMat_apply, one_pow, mul_one, Fin.val_natAdd]
  norm_cast
  rw [add_comm P, add_assoc, Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Fin.sum_univ_eq_sum_range (fun k => i.val.choose k * (P + j.val).choose (P + k))]
  refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono j.isLt) ?_ ?_
  · intro k hk
    have : j.val < k := by simpa [Nat.succ_le_iff] using (Finset.mem_sdiff.mp hk).2
    rw [Nat.choose_eq_zero_of_lt (by omega : P + j.val<P + k), mul_zero]
  · intro k hk
    have := Finset.mem_range.mp hk
    rw [← Nat.choose_symm (by omega : P + k ≤ P + j.val), Nat.add_sub_add_left]

theorem pascalInv_mul (P : ℕ) : pascalInv P * pascal P = 1 := by
  rw [pascal_factor, pascalInv, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (tailTr P 1),
      ← transpose_mul, translateMat_mul le_rfl, add_neg_cancel, translateMat_zero,
      transpose_one, Matrix.one_mul, tail_mul]

theorem choose_le_exp (n k : ℕ) : (n.choose k : ℝ) ≤ exp n := by
  calc
    _ ≤ (2 : ℝ)^n := by exact_mod_cast Nat.choose_le_two_pow n k
    _ ≤ exp 1 ^ n := by
      gcongr
      exact (by norm_num : (2 : ℝ) ≤ 1 + 1).trans (Real.add_one_le_exp _)
    _ = exp n := by rw [← Real.exp_nat_mul, mul_one]

theorem pascalInv_small (P : ℕ) :
    MatSmall (4 * P) ((pascalInv P).map (Int.castRingHom ℂ)) := by
  have h (n : ℕ) : MatSmall n ((translateMat n n (-1)).map (Int.castRingHom ℂ)) := by
    intro i j
    simp [translateMat_apply, norm_pow]
    exact (choose_le_exp ..).trans (Real.exp_le_exp.mpr (Nat.cast_le.mpr j.isLt.le))
  have hp : MatSmall ((P + P : ℕ) : ℝ) ((tailTr P (-1)).map (Int.castRingHom ℂ)) :=
    (h (P + P)).submatrix (Fin.natAdd P) (Fin.natAdd P)
  rw [pascalInv, Matrix.map_mul, transpose_map]
  refine (hp.mul (h P).transpose).mono ?_
  rw [Fintype.card_fin, Nat.cast_add]
  linarith [Real.log_le_self (Nat.cast_nonneg (α := ℝ) P)]

/-! ### Exponential Cauchy kernel entries -/

variable {F : Type*} [Field F]

def trunc (n : ℕ) (z : F) : F :=
  ∑ k ∈ Finset.range (n + 1), z ^ k / k.factorial

/-- Signed row variant of the kernel in the paper with island shift one.
`i` will be the output jet index shifted up, `j` the input jet index.
`d` is the difference of positions, `w` the frequency. -/
def entry (i j : ℕ) (d : ℤ) (w : F) : F :=
  (i + j).choose j * (d : F)⁻¹ ^ (i + j + 1) * trunc (i + j) (-d * w)

theorem trunc_zero (n : ℕ) : trunc n (0 : F) = 1 := by
  simp [trunc, Finset.sum_range_succ']

theorem trunc_succ (n : ℕ) (z : F) :
    trunc (n + 1) z = trunc n z + z^(n + 1) / (n + 1).factorial :=
  Finset.sum_range_succ _ _

theorem norm_trunc (n : ℕ) (z : ℂ) : ‖trunc n z‖ ≤ exp ‖z‖ := by
  apply (norm_sum_le _ _).trans
  simp only [norm_div, norm_pow, Complex.norm_natCast]
  exact Real.sum_le_exp_of_nonneg (norm_nonneg _) _

private theorem trunc_deriv (n : ℕ) (z : ℂ) :
    HasDerivAt (trunc n) (trunc n z - z^n / n.factorial) z := by
  induction n with
  | zero => unfold trunc; simpa using hasDerivAt_const z (1 : ℂ)
  | succ n ih =>
    rw [trunc_succ, add_sub_cancel_right]
    rw [show trunc (n + 1) = (fun x : ℂ => trunc n x + x^(n + 1) / (n + 1).factorial)
          from funext (trunc_succ n)]
    convert! ih.add ((hasDerivAt_pow (n + 1) z).div_const ((n + 1).factorial : ℂ)) using 1
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
    field_simp
    ring

private theorem entry_deriv (i j : ℕ) {d : ℤ} (hd : d ≠ 0) (z : ℂ) :
    HasDerivAt (fun w => Complex.exp (d * w) * entry i j d w)
      (Complex.exp (d * z) * ((-z)^i / i.factorial) * ((-z)^j / j.factorial)) z := by
  unfold entry
  have h (b : ℂ) : HasDerivAt (fun w => b * w) b z := by
    simpa using (hasDerivAt_id' z).const_mul b
  convert! (h d).cexp.mul (((trunc_deriv (i + j) _).comp z (h (-d))).const_mul
    ((i + j).choose j * (d : ℂ)⁻¹ ^ (i + j + 1))) using 1
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  rw [Function.comp_apply, ← Nat.choose_symm_add, Nat.cast_add_choose]
  rw [inv_pow, pow_succ]
  field_simp [Nat.factorial_ne_zero]
  ring

theorem norm_entry (i j : ℕ) {d : ℤ} {a : ℝ} (hd : exp a ≤ |(d : ℝ)|) (w : ℂ) :
    ‖entry i j d w‖ ≤
      exp (i + j + (i + j + 1) * (-a) + ‖(d:ℂ) * w‖) := by
  apply norm_mul_le_exp
  · apply norm_mul_le_exp
    · rw [Complex.norm_natCast, ← Nat.cast_add i j]
      exact choose_le_exp ..
    · rw [norm_pow, norm_inv, Complex.norm_intCast, ← Nat.cast_add i j,
          ← Nat.cast_add_one, Real.exp_nat_mul, Real.exp_neg]
      gcongr
  · exact (norm_trunc ..).trans_eq (by rw [neg_mul, norm_neg])

/-! ### Slot matrices -/

variable {K : Type*} (u : K → ℕ)

/-- Target position minus source position. -/
def shift (k l : K) : ℤ := u k + 1 - (u l : ℤ)

theorem shift_self (k : K) : shift u k k = 1 := by unfold shift; ring

def Far : Prop := ∀ k l, k ≠ l → exp 20 ≤ |(shift u k l : ℝ)|

variable {u} in
theorem Far.abs (h : Far u) (k l : K) : exp 0 ≤ |(shift u k l : ℝ)| := by
  by_cases hk : k = l
  · simp [hk, shift_self]
  exact (Real.exp_le_exp.mpr (by norm_num : (0:ℝ) ≤ 20)).trans (h k l hk)

variable {u} in
theorem Far.ne (h : Far u) (k l : K) : shift u k l ≠ 0 := by
  intro he
  have := h.abs k l
  norm_num [he] at this

variable (P : ℕ)

abbrev Jet (K : Type*) (P : ℕ) := Fin P × K

/-- Unnormalized kernel. -/
def base (w : F) : Matrix (Jet K P) (Jet K P) F :=
  Matrix.of fun i j => entry (P + i.1.val) j.1.val (shift u i.2 j.2) w

/-- Arithmetic change-of-island instruction on the jet/slot registers. -/
def raw (w : F) : Matrix (Jet K P) (Jet K P) F :=
  Matrix.of fun i j => ∑ t, (pascalInv P i.1 t : F) * base u P w (t, i.2) j

/-- Effect of transition in flat coordinates. -/
def twist (w : ℂ) (A : Matrix (Jet K P) (Jet K P) ℂ) :
    Matrix (Jet K P) (Jet K P) ℂ :=
  Matrix.of fun i j => Complex.exp (shift u i.2 j.2 * w) * A i j

theorem twist_zero (A : Matrix (Jet K P) (Jet K P) ℂ) : twist u P 0 A = A := by
  ext; simp [twist]

theorem raw_map {L : Type*} [Field L] (σ : F →+* L) (w : F) :
    (raw u P w).map σ = raw u P (σ w) := by
  ext; simp [raw, base, entry, trunc]

section

variable [Fintype K] [DecidableEq K]

variable (K F) in
def normMat : Matrix (Jet K P) (Jet K P) F :=
  Matrix.blockDiagonal fun _ => (pascalInv P).map (Int.castRingHom F)

omit [Fintype K] in
theorem normMat_small : MatSmall (4 * P) (normMat ℂ K P) := by
  intro i j
  rw [normMat, Matrix.blockDiagonal_apply]
  split
  · exact pascalInv_small P _ _
  · simpa using (Real.exp_pos (4 * P)).le

theorem twist_raw (w : ℂ) :
    twist u P w (raw u P w) = normMat ℂ K P * twist u P w (base u P w) := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type_right, Fintype.sum_eq_single i.2]
  · simp only [normMat, blockDiagonal_apply, twist, of_apply, raw, ↓reduceIte,
      Matrix.map_apply, Int.coe_castRingHom, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  · intro l hl
    simp [normMat, blockDiagonal_apply, Ne.symm hl]

end

/-- The pure transition (`w=0`) acts by identity on matching slots. -/
theorem raw_match (k : K) (i j : Fin P) :
    raw u P (0 : F) (i, k) (j, k) = if i = j then 1 else 0 := by
  have h := congrArg (fun M => (M i j : ℤ)) (pascalInv_mul P)
  apply_fun (Int.cast : ℤ → F) at h
  simpa [raw, base, shift_self, entry, trunc_zero, pascal, Matrix.one_apply,
    Matrix.mul_apply, apply_ite Int.cast] using h

theorem norm_base {a : ℝ} (ha : 0 ≤ a) (w : ℂ) (i j : Jet K P)
    (hd : exp a ≤ |(shift u i.2 j.2 : ℝ)|) :
    ‖base u P w i j‖ ≤ exp ((3 - a) * P + ‖shift u i.2 j.2 * w‖) := by
  apply (norm_entry (P + i.1.val) j.1.val hd w).trans
  apply Real.exp_le_exp.mpr
  push_cast
  have hi : (i.1.val : ℝ) ≤ P := Nat.cast_le.mpr i.1.isLt.le
  have hj : (j.1.val : ℝ) ≤ P := Nat.cast_le.mpr j.1.isLt.le
  nlinarith [Nat.cast_nonneg (α := ℝ) i.1.val, Nat.cast_nonneg (α := ℝ) j.1.val]

theorem norm_raw {a : ℝ} (ha : 0 ≤ a) (w : ℂ) (i j : Jet K P)
    (hd : exp a ≤ |(shift u i.2 j.2 : ℝ)|) :
    ‖raw u P w i j‖ ≤ exp ((8 - a) * P + ‖shift u i.2 j.2 * w‖) := by
  apply (norm_sum_le_exp (fun t => norm_mul_le_exp
    (b := (3 - a) * P + ‖shift u i.2 j.2 * w‖) (pascalInv_small P i.1 t)
    (norm_base u P ha w (t, i.2) j hd))).trans
  rw [Fintype.card_fin]
  apply Real.exp_le_exp.mpr
  linarith [Real.log_le_self (Nat.cast_nonneg (α := ℝ) P)]

variable {u} in
theorem pure_small [DecidableEq K] (h : Far u) :
    MatSmall (-(P : ℝ)) (raw u P (0 : ℂ) - 1) := by
  rintro ⟨i, k⟩ ⟨j, l⟩
  rw [Matrix.sub_apply, Matrix.one_apply]
  by_cases hk : k = l
  · subst l
    simpa [raw_match] using (Real.exp_pos (-(P : ℝ))).le
  · rw [ite_eq_right (by simp [hk]), sub_zero]
    apply (norm_raw u P (by norm_num : (0 : ℝ) ≤ 20) 0 (i, k) (j, l) (h k l hk)).trans
    rw [mul_zero, norm_zero, add_zero]
    exact Real.exp_le_exp.mpr (by linarith)

/-! ### The low rank approximation -/

private def path (w z : ℂ) : Matrix (Jet K P) (Jet K P) ℂ :=
  twist u P (w * z) (base u P (w * z))

variable {u} in
private theorem path_deriv (h : Far u) (w : ℂ) (i j : Jet K P) (z : ℂ) :
    HasDerivAt (fun z => path u P w z i j)
      (Complex.exp (shift u i.2 j.2 * (w * z)) *
       ((-(w * z))^(P + i.1.val) / (P + i.1.val).factorial) *
       ((-(w * z))^j.1.val / j.1.val.factorial) * w) z :=
  (entry_deriv _ _ (h.ne _ _) (w * z)).comp z
    (show HasDerivAt (fun z => w * z) w z by simpa using (hasDerivAt_id' z).const_mul w)

variable {P u} [Fintype K]

private theorem near_path (h : Far u) (hp : 2 ≤ P) {w : ℂ} {c : ℝ}
    (hc : ∀ k l, ‖shift u k l * w‖ ≤ c) (N : ℕ) :
    Near N ((3 + 2 * c) * P - N * log P) (path u P w 1) (path u P w 0) := by
  let G (z : ℂ) : Matrix (Jet K P) Unit ℂ := Matrix.of fun i _ =>
    Complex.exp ((u i.2 + 1 : ℂ) * (w * z)) *
      ((-(w * z))^(P + i.1.val) / (P + i.1.val).factorial)
  let H (z : ℂ) : Matrix Unit (Jet K P) ℂ := Matrix.of fun _ j =>
    Complex.exp (-(u j.2 : ℂ) * (w * z)) *
      ((-(w * z))^j.1.val / j.1.val.factorial) * w
  nth_rw 1 [show (N : ℝ) = (Fintype.card Unit : ℝ) * N from by simp] -- only rank
  refine near_of_deriv (G := G) (H := H) (by exact_mod_cast hp) ?_ ?_ ?_ ?_ ?_ N
  · intro i j
    exact Differentiable.diffContOnCl (fun z => (path_deriv P h w i j z).differentiableAt)
  · intro z hz i j
    have hz' : ‖z‖ = P := by simpa using hz
    apply (norm_mul_le_exp (Complex.norm_exp_le_exp_norm _)
      (norm_base u P le_rfl (w * z) i j (h.abs ..))).trans
    rw [← mul_assoc, norm_mul, hz']
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right (hc i.2 j.2) (Nat.cast_nonneg (α := ℝ) P)]
  · intro i j; dsimp [G]; fun_prop
  · intro i j; dsimp [H]; fun_prop
  · intro i j
    apply Filter.Eventually.of_forall
    intro z
    beta_reduce
    rw [(path_deriv P h w i j z).deriv, Matrix.mul_apply, Fintype.sum_unique]
    simp only [G, H, of_apply, shift]
    push_cast
    rw [sub_eq_add_neg, add_mul (_+1), Complex.exp_add]
    ring

/-- For fixed frequency and slot positions, the instruction has exponentially
bounded entries; after twisting it agrees with the pure kernel to precision
`N log P - O(P)`, up to rank `N`. -/
theorem analytic_bounds (h : Far u) (w : ℂ) :
    ∃ C : ℝ, ∀ P : ℕ, 2 ≤ P →
      MatSmall (C * P) (raw u P w) ∧ ∀ N : ℕ,
      Near N (C * P - N * log P) (twist u P w (raw u P w)) (raw u P 0) := by
  classical
  obtain ⟨c, hc⟩ := (Set.finite_range
    (fun x : K × K => ‖shift u x.1 x.2 * w‖)).bddAbove
  have hc' k l : ‖shift u k l * w‖ ≤ |c| :=
    (hc (Set.mem_range_self (k, l))).trans (le_abs_self _)
  refine ⟨8 + 2*|c| + Fintype.card K, fun P hp => ?_⟩
  constructor
  · intro i j
    apply (norm_raw u P le_rfl w i j (h.abs ..)).trans
    apply Real.exp_le_exp.mpr
    have : (2:ℝ) ≤ P := by exact_mod_cast hp
    nlinarith [hc' i.2 j.2, abs_nonneg c, Nat.cast_nonneg (α := ℝ) (Fintype.card K)]
  · intro N
    have hn := near_path h hp hc' N
    rw [path, path, mul_zero, mul_one] at hn
    rw [← twist_zero u P (raw u P 0), twist_raw, twist_raw]
    refine (hn.mul_left (normMat_small P)).mono le_rfl ?_
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    linarith [Real.log_le_self (show 0 ≤ (P:ℝ) * Fintype.card K by positivity)]

end OAI.NumberTheory.Transcendence.Exponential.Instructions.Kernel
