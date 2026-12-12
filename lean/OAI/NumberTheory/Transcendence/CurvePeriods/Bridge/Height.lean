module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Exchange
public import OAI.NumberTheory.Transcendence.Shared.MatOp

/-!
# Height calculus for the exchange and bridge

Operations respecting `GateHeight` etc.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

open MvPolynomial
open scoped Matrix Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm Kronecker

set_option maxSynthPendingDepth 4

variable {m n k l ι V : Type*} {b b' : ℝ} {d d' : qbar}
local notation "P" => MvPolynomial V qbar
variable {A : Matrix m n (MvPolynomial V qbar)}

theorem C_mem_ints : C d ∈ ints V ↔ IsIntegral ℤ d :=
  C_mem_coeffsSubring

theorem ints_mul {x y : P} (h : C d * x ∈ ints V) (h' : C d' * y ∈ ints V) :
    C (d * d') * (x * y) ∈ ints V := by
  rw [map_mul, mul_mul_mul_comm]
  exact mul_mem h h'

theorem clears_one : Clears 1 A ↔ ∀ i j, A i j ∈ ints V := by
  simp only [Clears, map_one, one_mul]

namespace Clears

theorem zero : Clears d (0 : Matrix m n P) := by
  intro i j
  rw [Matrix.zero_apply, mul_zero]
  exact zero_mem _

theorem one [DecidableEq m] : Clears 1 (1 : Matrix m m P) := by
  refine clears_one.mpr fun i j ↦ ?_
  rw [Matrix.one_apply]
  split
  · exact one_mem _
  · exact zero_mem _

theorem mul_right (h : Clears d A) (h' : IsIntegral ℤ d') : Clears (d * d') A := by
  intro i j
  rw [map_mul, mul_right_comm]
  exact mul_mem (h i j) (C_mem_ints.mpr h')

theorem add {B : Matrix m n P} (h : Clears d A) (h' : Clears d B) :
    Clears d (A + B) := by
  intro i j
  rw [Matrix.add_apply, mul_add]
  exact add_mem (h i j) (h' i j)

theorem sum {s : Finset ι} {A : ι → Matrix m n P} (h : ∀ i ∈ s, Clears d (A i)) :
    Clears d (∑ i ∈ s, A i) := by
  intro i j
  rw [Matrix.sum_apply, Finset.mul_sum]
  exact sum_mem fun t ht ↦ h t ht i j

theorem mul [Fintype n] {B : Matrix n k P} (h : Clears d A) (h' : Clears d' B) :
    Clears (d * d') (A * B) := by
  intro i j
  rw [Matrix.mul_apply, Finset.mul_sum]
  exact sum_mem fun t _ ↦ ints_mul (h i t) (h' t j)

theorem kronecker {B : Matrix k l P} (h : Clears d A) (h' : Clears d' B) :
    Clears (d * d') (A ⊗ₖ B) :=
  fun i j ↦ ints_mul (h i.1 j.1) (h' i.2 j.2)

theorem submatrix (h : Clears d A) (u : k → m) (v : l → n) :
    Clears d (A.submatrix u v) :=
  fun i j ↦ h (u i) (v j)

theorem blockDiagonal [DecidableEq ι] {A : ι → Matrix m n P} (h : ∀ i, Clears d (A i)) :
    Clears d (Matrix.blockDiagonal A) := by
  intro i j
  rw [Matrix.blockDiagonal_apply]
  split
  · exact h _ _ _
  · rw [mul_zero]; exact zero_mem _

end Clears

section
variable {R S F : Type*} [Semiring R] [Semiring S] [FunLike F R S] [RingHomClass F R S]

theorem mapMat_kronecker (f : F) (A : Matrix m n R) (B : Matrix k l R) :
    (A ⊗ₖ B).map f = A.map f ⊗ₖ B.map f :=
  Matrix.ext fun i j ↦ map_mul f (A i.1 j.1) (B i.2 j.2)

theorem mapMat_sum (f : F) (s : Finset ι) (A : ι → Matrix m n R) :
    (∑ i ∈ s, A i).map f = ∑ i ∈ s, (A i).map f :=
  Matrix.ext fun i j ↦ by simp only [Matrix.map_apply, Matrix.sum_apply, map_sum]

end

variable [Fintype m] [Fintype n] [Fintype k] [Fintype l]

namespace House

theorem mono (h : House b A) (hle : b ≤ b') : House b' A :=
  fun σ ↦ (h σ).trans (Real.exp_le_exp.mpr hle)

theorem zero : House b (0 : Matrix m n P) := by
  intro σ
  rw [Matrix.map_zero _ (map_zero _), norm_zero]
  exact (Real.exp_pos _).le

theorem one [DecidableEq m] : House 0 (1 : Matrix m m P) := by
  intro σ
  rw [Matrix.map_one _ (map_zero _) (map_one _), Real.exp_zero]
  exact Matrix.opNorm_one_le

theorem mul {B : Matrix n k P} (h : House b A) (h' : House b' B) :
    House (b + b') (A * B) := by
  intro σ
  rw [Matrix.map_mul, Real.exp_add]
  exact (Matrix.linfty_opNorm_mul ..).trans
    (mul_le_mul (h σ) (h' σ) (norm_nonneg _) (Real.exp_pos _).le)

theorem kronecker {B : Matrix k l P} (h : House b A) (h' : House b' B) :
    House (b + b') (A ⊗ₖ B) := by
  intro σ
  rw [mapMat_kronecker, Real.exp_add]
  exact (Matrix.opNorm_kronecker_le ..).trans
    (mul_le_mul (h σ) (h' σ) (norm_nonneg _) (Real.exp_pos _).le)

theorem submatrix (h : House b A) (u : k → m) {v : l → n} (hv : Function.Injective v) :
    House b (A.submatrix u v) :=
  fun σ ↦ ((A.map (map σ)).opNorm_submatrix_le u hv).trans (h σ)

theorem blockDiagonal [Fintype ι] [DecidableEq ι] {A : ι → Matrix m n P}
    (h : ∀ i, House b (A i)) : House b (Matrix.blockDiagonal A) := by
  intro σ
  rw [Matrix.blockDiagonal_map _ _ (map_zero _)]
  exact Matrix.opNorm_blockDiagonal_le (Real.exp_pos _).le fun i ↦ h i σ

theorem sum {s : Finset ι} {A : ι → Matrix m n P} (h : ∀ i ∈ s, House b (A i))
    (hle : s.card * Real.exp b ≤ Real.exp b') :
    House b' (∑ i ∈ s, A i) := by
  intro σ
  rw [mapMat_sum]
  refine (norm_sum_le ..).trans (le_trans ?_ hle)
  rw [← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun i hi ↦ h i hi σ

end House

namespace Budget

theorem mono (h : Budget b d A) (hle : b ≤ b') : Budget b' d A :=
  ⟨h.den.mono hle, h.clears, h.house.mono hle⟩

theorem height (h : Budget b d A) : GateHeight b A := ⟨d, h⟩

theorem zero (h : Den b d) : Budget b d (0 : Matrix m n P) :=
  ⟨h, .zero, .zero⟩

theorem one [DecidableEq m] : Budget 0 1 (1 : Matrix m m P) :=
  ⟨.one, .one, .one⟩

theorem mul {B : Matrix n k P} (h : Budget b d A) (h' : Budget b' d' B) :
    Budget (b + b') (d * d') (A * B) :=
  ⟨h.den.mul h'.den, h.clears.mul h'.clears, h.house.mul h'.house⟩

theorem kronecker {B : Matrix k l P} (h : Budget b d A) (h' : Budget b' d' B) :
    Budget (b + b') (d * d') (A ⊗ₖ B) :=
  ⟨h.den.mul h'.den, h.clears.kronecker h'.clears, h.house.kronecker h'.house⟩

theorem submatrix (h : Budget b d A) (u : k → m) {v : l → n} (hv : Function.Injective v) :
    Budget b d (A.submatrix u v) :=
  ⟨h.den, h.clears.submatrix u v, h.house.submatrix u hv⟩

theorem blockDiagonal [Fintype ι] [DecidableEq ι] {A : ι → Matrix m n P}
    (hd : Den b d) (h : ∀ i, Budget b d (A i)) : Budget b d (Matrix.blockDiagonal A) :=
  ⟨hd, .blockDiagonal (fun i ↦ (h i).clears), .blockDiagonal (fun i ↦ (h i).house)⟩

theorem sum {s : Finset ι} {A : ι → Matrix m n P}
    (hd : Den b' d) (h : ∀ i ∈ s, Budget b d (A i))
    (hle : s.card * Real.exp b ≤ Real.exp b') :
    Budget b' d (∑ i ∈ s, A i) :=
  ⟨hd, .sum (fun i hi ↦ (h i hi).clears), .sum (fun i hi ↦ (h i hi).house) hle⟩

end Budget

namespace GateHeight

theorem mono (h : GateHeight b A) (hle : b ≤ b') : GateHeight b' A :=
  let ⟨_, h⟩ := h; (h.mono hle).height

theorem zero : GateHeight 0 (0 : Matrix m n P) :=
  (Budget.zero .one).height

theorem one [DecidableEq m] : GateHeight 0 (1 : Matrix m m P) :=
  Budget.one.height

theorem mul {B : Matrix n k P} (h : GateHeight b A) (h' : GateHeight b' B) :
    GateHeight (b + b') (A * B) :=
  let ⟨_, h⟩ := h; let ⟨_, h'⟩ := h'
  (h.mul h').height

theorem kronecker {B : Matrix k l P} (h : GateHeight b A) (h' : GateHeight b' B) :
    GateHeight (b + b') (A ⊗ₖ B) :=
  let ⟨_, h⟩ := h; let ⟨_, h'⟩ := h'
  (h.kronecker h').height

theorem submatrix (h : GateHeight b A) (u : k → m) {v : l → n} (hv : Function.Injective v) :
    GateHeight b (A.submatrix u v) :=
  let ⟨_, h⟩ := h; (h.submatrix u hv).height

end GateHeight

end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge
