module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Height
public import OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Affine
public import Mathlib.RingTheory.PowerSeries.Basic
import OAI.NumberTheory.Transcendence.Shared.PolyAction.Bounds

/-!
# Clock bounds and frame changes

Norm, degree and integral-ring estimates for basic affine operators.

We also establish the filtration bound for frame corrections in loop
models. For power series matrices acting on slow variables from slice
`i`, equal to the identity modulo `X ^ l i`, the joint matrix's `n`th
coefficient lies in filtration `n / l i`. This amounts, after recentering,
to divisibility bounds for translation matrices.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods

open PolyAction
open scoped Matrix Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm
set_option maxSynthPendingDepth 4

variable {I C Y : Type} [Fintype I] [Fintype C] [Fintype Y]
variable {R V : Type*}

namespace Clock

/-! ## Norm and degree -/

section
variable [SeminormedCommRing R] [NormOneClass R]
variable (k : Clock I C Y) {B : ℝ}
variable {M : Matrix (Alphabet I C Y) (Alphabet I C Y) R} {v : Alphabet I C Y → R}

theorem norm_aff_le_of_sum (hB : 1 ≤ B) (h : ∀ x, (∑ y, ‖M x y‖) + ‖v x‖ ≤ B) :
    ‖k.aff M v‖ ≤ Fintype.card k.Idx * B ^ k.order :=
  Matrix.opNorm_le_card (by positivity) fun d e ↦
    norm_affMat_le_of_sum hB h (Idx.toMon k e) (Idx.toMon k d)

theorem norm_aff_le (hB : 1 ≤ B) (hM : ∀ x y, ‖M x y‖ ≤ B) (hv : ∀ x, ‖v x‖ ≤ B) :
    ‖k.aff M v‖ ≤ Fintype.card k.Idx *
      ((Fintype.card (Alphabet I C Y) + 1 : ℝ) * B) ^ k.order :=
  Matrix.opNorm_le_card (by positivity) fun d e ↦
    norm_affMat_le hB hM hv (Idx.toMon k e) (Idx.toMon k d)

theorem norm_shift_le (hB : 0 ≤ B) (hv : ∀ x, ‖v x‖ ≤ B) :
    ‖k.shift v‖ ≤ Fintype.card k.Idx * (1 + B) ^ k.order := by
  classical
  rw [shift_eq]
  apply norm_aff_le_of_sum _ (le_add_of_nonneg_right hB)
  intro x
  exact add_le_add ((Matrix.row_le_opNorm _ x).trans Matrix.opNorm_one_le) (hv x)

theorem norm_yMat_le (hB : 1 ≤ B) {M : I → Matrix Y Y R} (hM : ∀ i, ‖M i‖ ≤ B) :
    ‖yMat C M‖ ≤ B := by
  classical
  rw [yMat_eq]
  apply Matrix.opNorm_blockDiagonal_le (by positivity)
  intro i
  apply (Matrix.opNorm_fromBlocks_le ..).trans
  rw [norm_zero, norm_zero, add_zero, zero_add]
  exact max_le (Matrix.opNorm_one_le.trans hB) (hM i)

theorem norm_yLift_le (hB : 1 ≤ B) {M : I → Matrix Y Y R} (hM : ∀ i, ‖M i‖ ≤ B) :
    ‖k.yLift M‖ ≤ Fintype.card k.Idx * B ^ k.order := by
  apply norm_aff_le_of_sum _ hB
  intro x
  simpa using ((yMat C M).row_le_opNorm x).trans (norm_yMat_le hB hM)

end

section
variable [CommSemiring R] (k : Clock I C Y)

theorem yLift_graded [DecidableEq I] (P : ℕ → R → Prop)
    (zero : ∀ n, P n 0) (one : P 0 1)
    (add : ∀ {n a b}, P n a → P n b → P n (a + b))
    (mul : ∀ {m n a b}, P m a → P n b → P (m + n) (a * b))
    (mono : ∀ {m n a}, P m a → m ≤ n → P n a)
    (i : I) {M : I → Matrix Y Y R} (hM : ∀ j x y, P (if j = i then 1 else 0) (M j x y)) (d e) :
    P (k.total i) (k.yLift M d e) := by
  classical
  refine mono ?_ (e.total_le i)
  rw [yLift, aff_apply]
  refine coeff_monoEval_graded (fun m ↦ P (totalGrade i m))
    (fun _ ↦ zero _) (by rwa [map_zero]) (fun h ↦ add h)
    (fun h h' ↦ by rw [map_add]; exact mul h h') ?_ _ _
  intro x
  refine coeff_affine_prop (P _) (zero _) ?_ (zero _)
  intro y
  rw [yMat_eq, Matrix.blockDiagonal_apply]
  split
  · rcases x with ⟨c | z, j⟩ <;> rcases y with ⟨c' | z', j'⟩
    · rw [Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
      split
      · exact mono one (Nat.zero_le _)
      · exact zero _
    · exact zero _
    · exact zero _
    · rw [totalGrade_single]; exact hM j z z'
  · exact zero _

open MvPolynomial

theorem weight_yLift [DecidableEq I] (w : (V →₀ ℕ) →+ ℕ) (i : I)
    {M : I → Matrix Y Y (MvPolynomial V R)}
    (hM : ∀ j x y, ∀ n ∈ (M j x y).support, w n ≤ if j = i then 1 else 0) (d e) :
    ∀ n ∈ (k.yLift M d e).support, w n ≤ k.total i := by
  classical
  refine yLift_graded k (fun m a ↦ ∀ n ∈ support a, w n ≤ m)
    (by simp) ?_ ?_ ?_ (fun h hle n hn ↦ (h n hn).trans hle) i hM d e
  · intro n hn
    have : n = 0 := by
      by_contra h
      exact mem_support_iff.mp hn (by simp [coeff_one, Ne.symm h])
    rw [this, map_zero]
  · intro _ _ _ ha hb n hn
    exact (Finset.mem_union.mp (support_add hn)).elim (ha n) (hb n)
  · intro _ _ _ _ ha hb n hn
    obtain ⟨p, hp, q, hq, rfl⟩ := mem_support_mul hn
    rw [map_add]
    exact add_le_add (ha p hp) (hb q hq)

variable {v : Alphabet I C Y → MvPolynomial V R} {D : ℕ}

theorem degree_aff_le {M : Matrix (Alphabet I C Y) (Alphabet I C Y) (MvPolynomial V R)}
    (hM : ∀ x y, (M x y).totalDegree ≤ D) (hv : ∀ x, (v x).totalDegree ≤ D) (d e) :
    (k.aff M v d e).totalDegree ≤ k.order * D :=
  totalDegree_affMat_le hM hv (Idx.toMon k e) (Idx.toMon k d)

theorem degree_shift_le (hv : ∀ x, (v x).totalDegree ≤ D) (d e) :
    (k.shift v d e).totalDegree ≤ k.order * D := by
  classical
  rw [shift_eq]
  refine degree_aff_le k ?_ hv d e
  intro x y
  rw [Matrix.one_apply]
  split <;> simp

end

/-! ## Integrality -/

section
open Bridge MvPolynomial

variable (k : Clock I C Y) {v : Alphabet I C Y → MvPolynomial V qbar}

theorem clears_aff {M : Matrix (Alphabet I C Y) (Alphabet I C Y) (MvPolynomial V qbar)}
    (hM : ∀ x y, M x y ∈ ints V) (hv : ∀ x, v x ∈ ints V) :
    Clears 1 (k.aff M v) := by
  rw [clears_one]
  intro d e
  rw [aff_apply]
  refine coeff_monoEval_graded (fun _ a ↦ a ∈ ints V)
    (fun _ ↦ zero_mem _) (one_mem _) (fun h ↦ add_mem h) (fun h ↦ mul_mem h) ?_ _ _
  exact fun x ↦ coeff_affine_prop (· ∈ ints V) (zero_mem _) (hM x) (hv x)

theorem clears_shift (hv : ∀ x, v x ∈ ints V) : Clears 1 (k.shift v) := by
  classical
  rw [shift_eq]
  exact clears_aff k (clears_one.mp Clears.one) hv

end
end Clock

namespace Bridge
open MvPolynomial

theorem map_int_mem (p : MvPolynomial V ℤ) : map (Int.castRingHom qbar) p ∈ ints V := by
  refine mem_ints.mpr fun e ↦ ?_
  rw [coeff_map_apply]
  exact isIntegral_intCast _

theorem Clears.of_int {m n : Type*} (A : Matrix m n (MvPolynomial V ℤ)) :
    Clears 1 (A.map (map (Int.castRingHom qbar))) :=
  clears_one.mpr fun x y ↦ map_int_mem (A x y)

end Bridge

/-! ## Frame corrections -/

namespace Clock

variable [CommRing R]

section
variable {S : Type*} [CommRing S] [Algebra R S] {m n p : Type*} [Fintype n]

theorem matrix_linear_mul (f : S →ₗ[R] R) (A : Matrix m n R) (B : Matrix n p S) :
    (A.map (algebraMap R S) * B).map f = A * B.map f :=
  Matrix.ext fun i j ↦ by
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, ← Algebra.smul_def, map_smul,
      smul_eq_mul]

theorem matrix_mul_linear (f : S →ₗ[R] R) (A : Matrix m n S) (B : Matrix n p R) :
    (A * B.map (algebraMap R S)).map f = A.map f * B := by
  apply Matrix.transpose_injective
  rw [← Matrix.transpose_map, Matrix.transpose_mul, ← Matrix.transpose_map,
    matrix_linear_mul, Matrix.transpose_mul, Matrix.transpose_map]

theorem center_linear {a b : Clock I C Y} (f : S →ₗ[R] R)
    (u : Alphabet I C Y → R) (F : Matrix b.Idx a.Idx S) :
    center u (F.map f) = (center (algebraMap R S ∘ u) F).map f := by
  have h : -(algebraMap R S ∘ u) = algebraMap R S ∘ (-u) :=
    funext fun x ↦ (map_neg (algebraMap R S) (u x)).symm
  rw [center, center, h, ← shift_map, ← shift_map, matrix_mul_linear, matrix_linear_mul]

end

section
variable (k : Clock I C Y)
    {M : Matrix (Alphabet I C Y) (Alphabet I C Y) R}
    {v : Alphabet I C Y → R} {z : R} {i : I}

omit [Fintype I] [Fintype C] [Fintype Y] in
theorem dvd_monoEval (h : ∀ x, x.2 = i → z ∣ v x) (c : C) (d : Mon I C Y) :
    z ^ flag i c d ∣ monoEval d v := by
  classical
  induction d using Finsupp.induction_single_one with
  | zero => simp
  | step d x ih =>
    rw [map_add, flag_single, pow_add, monoEval_add, monoEval_single, pow_one]
    apply mul_dvd_mul ih
    split
    · rename_i hx
      rw [pow_one]
      apply h
      rcases x with ⟨c' | y, _⟩
      · exact hx.1
      · exact hx
    · rw [pow_zero]; exact one_dvd _

theorem dvd_shift (h : ∀ x, x.2 = i → z ∣ v x) (c : C) (d e : k.Idx) :
    z ^ (flag i c e.val - flag i c d.val) ∣ k.shift v d e := by
  by_cases hle : d.val ≤ e.val
  · have hf := congrArg (flag i c) (tsub_add_cancel_of_le hle)
    rw [map_add] at hf
    have : flag i c e.val - flag i c d.val = flag i c (e.val - d.val) := by omega
    rw [this, shift_apply]
    exact dvd_mul_of_dvd_right (dvd_monoEval h c _) _
  · rw [shift_eq_zero _ _ hle]
    exact dvd_zero _

theorem dvd_aff (hM : Upper M) (h : ∀ x, x.2 = i → z ∣ v x) (c : C) (d e : k.Idx) :
    z ^ (flag i c e.val - flag i c d.val) ∣ k.aff M v d e := by
  have : k.aff M v = k.aff M 0 * k.shift v := by rw [aff_mul_shift, zero_add]
  rw [this, Matrix.mul_apply]
  apply Finset.dvd_sum
  intro f _
  by_cases h0 : k.aff M 0 d f = 0
  · rw [h0, zero_mul]; exact dvd_zero _
  have hf : flag i c f.val ≤ flag i c d.val := aff_zero_drop k hM h0 i c
  apply dvd_mul_of_dvd_right
  exact (pow_dvd_pow z (Nat.sub_le_sub_left hf _)).trans (dvd_shift k h c f e)

variable [DecidableEq Y]

theorem dvd_center_yLift {M : I → Matrix Y Y R} (h : ∀ x y, z ∣ (M i - 1) x y)
    (u : Alphabet I C Y → R) (c : C) (d e : k.Idx) :
    z ^ (flag i c e.val - flag i c d.val) ∣ center u (k.yLift M) d e := by
  classical
  rw [yLift, center_aff k (yMat_upper _), add_zero]
  refine dvd_aff k (yMat_upper _) ?_ c d e
  intro x hx
  have : yMat C M *ᵥ u - u = (yMat C M - yMat C (fun _ ↦ 1)) *ᵥ u := by
    rw [Matrix.sub_mulVec, yMat_one, Matrix.one_mulVec]
  rw [this]
  apply Finset.dvd_sum
  intro y _
  apply dvd_mul_of_dvd_left
  beta_reduce
  rw [Matrix.sub_apply, yMat_eq, yMat_eq, Matrix.blockDiagonal_apply, Matrix.blockDiagonal_apply]
  split
  · rw [hx]
    rcases x with ⟨c' | v, j⟩ <;> rcases y with ⟨c'' | w, j'⟩
    · simp
    · simp
    · simp
    · exact h v w
  · simp

end

open PowerSeries

/-- Frame correction filtration. -/
theorem filtered_yLift_coeff [DecidableEq Y] (k : Clock I C Y)
    {M : I → Matrix Y Y (PowerSeries R)} {l : I → ℕ} (hl : ∀ i, 0 < l i)
    (h : ∀ i x y, X ^ l i ∣ (M i - 1) x y) (n : ℕ) :
    Filtered (fun i ↦ n / l i) ((k.yLift M).map (coeff n)) where
  rise := (aff_rise k (yMat_upper M) 0).map _ (map_zero _)
  drop u := by
    change Routed _ (center u _)
    rw [center_linear]
    intro d e hne i c
    by_contra hle
    apply hne
    rw [Matrix.map_apply]
    have hd := dvd_center_yLift k (h i) (algebraMap R (PowerSeries R) ∘ u) c d e
    rw [← pow_mul, Nat.mul_comm, X_pow_dvd_iff] at hd
    apply hd n
    rw [← Nat.div_lt_iff_lt_mul (hl i)]
    beta_reduce at hle
    omega

end Clock
end OAI.NumberTheory.Transcendence.CurvePeriods
