module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Matrices with polynomial entries acting on an axis of coefficients

Matrix manipulation used by the ε-packet construction in paper 1 §B.
* Block formulas for multiplying with matrices acting trivially on
  one factor.
* Truncated coefficient matrices in one variable.
* Intertwining of coefficient matrices through rectangular inclusions
  or projections, and evaluation maps.
* Residue pairing.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.B
open Matrix
open scoped Kronecker

/-! ## Blocks, indexed by the left factor -/

variable {I J K R S : Type} {P Q : Type}

def bL (A : Matrix (I × P) (J × Q) R) (i : I) (j : J) : Matrix P Q R :=
  A.submatrix (Prod.mk i) (Prod.mk j)

lemma extL {A B : Matrix (I × P) (J × Q) R}
    (h : ∀ i j, bL A i j = bL B i j) : A = B := by
  ext ⟨i,x⟩ ⟨j,y⟩
  exact congrFun (congrFun (h i j) x) y

variable [CommSemiring R] [CommSemiring S] {T : Type}

lemma bL_mul [Fintype J] [Fintype Q]
    (A : Matrix (I × P) (J × Q) R) (B : Matrix (J × Q) (K × T) R) (i : I) (k : K) :
    bL (A * B) i k = ∑ j, bL A i j * bL B j k := by
  ext x y
  rw [Matrix.sum_apply]
  exact Fintype.sum_prod_type _

lemma bL_tensor (A : Matrix I J R) (B : Matrix P Q R) (i : I) (j : J) :
    bL (A ⊗ₖ B) i j = A i j • B := rfl

lemma bL_sum {ι : Type} (s : Finset ι) (f : ι → Matrix (I × P) (J × Q) R)
    (i : I) (j : J) :
    bL (∑ k ∈ s, f k) i j = ∑ k ∈ s, bL (f k) i j := by
  ext
  simp [bL, Matrix.sum_apply]

lemma bL_out [Fintype Q] [Fintype I] [DecidableEq I] (V : Matrix P Q R)
    (A : Matrix (I × Q) (J × T) R) (i : I) (j : J) :
    bL ((1 ⊗ₖ V) * A) i j = V * bL A i j := by
  simp only [bL_mul, bL_tensor, Matrix.smul_mul]
  simp [Matrix.one_apply]

lemma bL_in [Fintype Q] [Fintype J] [DecidableEq J] (V : Matrix Q T R)
    (A : Matrix (I × P) (J × Q) R) (i : I) (j : J) :
    bL (A * (1 ⊗ₖ V)) i j = bL A i j * V := by
  simp only [bL_mul, bL_tensor, Matrix.mul_smul]
  simp [Matrix.one_apply]

/-! ## Blocks, indexed by the right factor -/

def bR (A : Matrix (P × I) (Q × J) R) (i : I) (j : J) : Matrix P Q R :=
  A.submatrix (fun x => (x, i)) (fun x => (x, j))

omit [CommSemiring R] in
lemma extR {A B : Matrix (P × I) (Q × J) R}
    (h : ∀ i j, bR A i j = bR B i j) : A = B := by
  ext ⟨x,i⟩ ⟨y,j⟩
  exact congrFun (congrFun (h i j) x) y

lemma bR_mul [Fintype J] [Fintype Q]
    (A : Matrix (P × I) (Q × J) R) (B : Matrix (Q × J) (T × K) R) (i : I) (k : K) :
    bR (A * B) i k = ∑ j, bR A i j * bR B j k := by
  ext x y
  rw [Matrix.sum_apply]
  exact Fintype.sum_prod_type_right _

lemma bR_tensor (A : Matrix I J R) (B : Matrix P Q R) (i : I) (j : J) :
    bR (B ⊗ₖ A) i j = A i j • B := by ext; exact mul_comm ..

lemma bR_sum {ι : Type} (s : Finset ι) (f : ι → Matrix (P × I) (Q × J) R)
    (i : I) (j : J) :
    bR (∑ k ∈ s, f k) i j = ∑ k ∈ s, bR (f k) i j := by
  ext
  simp [bR, Matrix.sum_apply]

lemma bR_out [Fintype Q] [Fintype I] [DecidableEq I] (V : Matrix P Q R)
    (A : Matrix (Q × I) (T × J) R) (i : I) (j : J) :
    bR ((V ⊗ₖ 1) * A) i j = V * bR A i j := by
  simp only [bR_mul, bR_tensor, Matrix.smul_mul]
  simp [Matrix.one_apply]

lemma bR_in [Fintype Q] [Fintype J] [DecidableEq J] (V : Matrix Q T R)
    (A : Matrix (P × I) (Q × J) R) (i : I) (j : J) :
    bR (A * (V ⊗ₖ 1)) i j = bR A i j * V := by
  simp only [bR_mul, bR_tensor, Matrix.mul_smul]
  simp [Matrix.one_apply]

section Coeff

/-! ## Truncated multiplication -/

namespace Eps

open Polynomial

variable {m n : ℕ}

/-- Multiplication from n coefficients to the first m coefficients. -/
def expand (m n : ℕ) (A : Matrix I J R[X]) :
    Matrix (Fin m × I) (Fin n × J) R :=
  Matrix.of fun i j => (A i.2 j.2 * X ^ j.1.val).coeff i.1.val

lemma map_expand (f : R →+* S) (A : Matrix I J R[X]) :
    (expand m n A).map f = expand m n (A.map (Polynomial.map f)) := by
  ext
  simp [expand, ← Polynomial.coeff_map]

lemma expand_sum {ι : Type} (s : Finset ι) (A : ι → Matrix I J R[X]) :
    expand m n (∑ k ∈ s, A k) = ∑ k ∈ s, expand m n (A k) := by
  ext
  simp [expand, Matrix.sum_apply, Finset.sum_mul]

lemma expand_smul (r : R) (A : Matrix I J R[X]) :
    expand m n (C r • A) = r • expand m n A := by
  ext
  simp [expand, mul_assoc]

/-- Pack a column along the axis. -/
def packet (u : Fin n × I → R) (i : I) : R[X] :=
  ∑ j, C (u (j,i)) * X ^ j.val

lemma coeff_packet (u : Fin n × I → R) (j : Fin n) (i : I) :
    (packet u i).coeff j.val = u (j,i) := by
  simp [packet, coeff_X_pow, Fin.val_inj]

lemma map_packet (f : R →+* S) (u : Fin n × I → R) (i : I) :
    (packet u i).map f = packet (f ∘ u) i := by
  simp [packet, Polynomial.map_sum]

lemma expand_mulVec [Fintype J] (A : Matrix I J R[X]) (u : Fin n × J → R)
    (k : Fin m) (i : I) :
    (expand m n A *ᵥ u) (k,i) = ((A *ᵥ packet u) i).coeff k.val := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right, expand, Matrix.of_apply,
    packet, Finset.mul_sum, finsetSum_coeff]

  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun h _ => ?_
  rw [mul_comm (C _), ← mul_assoc, coeff_mul_C]

/-- Reverse the truncation axis with no change to side labels. -/
def reverse {R : Type} (u : Fin n × I → R) : Fin n × I → R :=
  fun k => u (k.1.rev,k.2)

@[simp] lemma reverse_reverse {R : Type} (u : Fin n × I → R) : reverse (reverse u) = u := by
  funext k
  simp [reverse]

lemma coeff_residue [Fintype I] (v : Fin m × I → R) (y : I → R[X]) :
    (packet (reverse v) ⬝ᵥ y).coeff (m-1) =
      v ⬝ᵥ (fun i => (y i.2).coeff i.1.val) := by
  simp only [dotProduct, packet, reverse, Finset.sum_mul, finsetSum_coeff,
    Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  change v (k.rev.rev,i) *
      (if k.rev.val ≤ m-1 then (y i).coeff (m-1-k.rev.val) else 0) = _
  rw [Fin.rev_rev, ite_eq_left (by omega), show m-1-k.rev.val = k.val by simp [Fin.rev]; omega]

lemma coeff_through [Fintype I] [Fintype J] (v : Fin m × I → R)
    (u : Fin n × J → R) (A : Matrix I J R[X]) :
    (packet (reverse v) ⬝ᵥ A *ᵥ packet u).coeff (m-1) =
      v ⬝ᵥ expand m n A *ᵥ u := by
  rw [coeff_residue]
  congr 1
  funext k
  exact (expand_mulVec _ _ _ _).symm

/-! ### Change of width -/

variable (R) in
def cut (m n : ℕ) : Matrix (Fin m) (Fin n) R :=
  Matrix.of fun i j => if i.val = j.val then 1 else 0

lemma cut_left {ℓ : ℕ} (A : Matrix (Fin ℓ) I R) (i : Fin m) (j : I) :
    (cut R m ℓ * A) i j = if h : i.val < ℓ then A ⟨i,h⟩ j else 0 := by
  by_cases h : i.val < ℓ
  · let k : Fin ℓ := ⟨i,h⟩
    simp [cut, Matrix.mul_apply, ← show k.val = i.val from rfl, Fin.val_inj]
  · have ne (k : Fin ℓ) : i.val ≠ k.val := fun he => h (he.symm ▸ k.isLt)
    simp [cut, Matrix.mul_apply, ne, h]

lemma cut_right {ℓ : ℕ} (A : Matrix I (Fin ℓ) R) (j : I) (i : Fin m) :
    (A * cut R ℓ m) j i = if h : i.val < ℓ then A j ⟨i,h⟩ else 0 := by
  have ht : (cut R ℓ m)ᵀ = cut R m ℓ := by ext; simp [cut, eq_comm]
  change (A * cut R ℓ m)ᵀ i j = _
  rw [transpose_mul, ht, cut_left]
  rfl

lemma cut_mul_cut (h : m ≤ n) : cut R m n * cut R n m = 1 := by
  ext
  rw [cut_left, dite_eq_left (by omega)]
  simp [cut, Matrix.one_apply, Fin.val_inj]

section
variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

lemma project {ℓ : ℕ} (hout : ℓ ≤ m)
    (A : Matrix I J R[X]) :
    (cut R ℓ m ⊗ₖ 1) * expand m n A =
      expand ℓ ℓ A * (cut R ℓ n ⊗ₖ 1) := by
  refine extR fun i j => ?_
  rw [bR_out, bR_in]
  ext k t
  rw [cut_left, dite_eq_left (by omega), cut_right]
  split_ifs with ht
  · rfl
  · change (A i j * X ^ t.val).coeff k.val = 0
    rw [coeff_mul_X_pow', ite_eq_right (by omega)]

end

/-- The degree condition ensuring no truncation. -/
def Fits (m n : ℕ) (A : Matrix I J R[X]) : Prop :=
  ∀ i j, (A i j).natDegree + n ≤ m

lemma Fits.deg_lt {A : Matrix I J R[X]} (h : Fits m n A)
    (i : I) (j : J) (t : Fin n) :
    (A i j * X ^ t.val).natDegree < m :=
  lt_of_le_of_lt natDegree_mul_le <|
    lt_of_lt_of_le (Nat.add_lt_add_left
      (lt_of_le_of_lt (natDegree_X_pow_le _) t.isLt) _) (h i j)

lemma Fits.includeLeft [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A : Matrix I J R[X]} (h : Fits m n A) {m' n' : ℕ} (hn : n ≤ n') :
    (cut R m' m ⊗ₖ 1) * expand m n A =
      expand m' n' A * (cut R n' n ⊗ₖ 1) := by
  refine extR fun i j => ?_
  rw [bR_out, bR_in]
  ext k t
  rw [cut_right, dite_eq_left (by omega), cut_left]
  split_ifs with hk
  · rfl
  · exact (coeff_eq_zero_of_natDegree_lt
      (lt_of_lt_of_le (h.deg_lt i j t) (Nat.not_lt.mp hk))).symm

end Eps

/-! ### Evaluation across a coefficient axis -/

/-- Weigh the blocks with scalars. -/
def cap (I : Type) [DecidableEq I] (v : P → R) : Matrix I (P × I) R :=
  Matrix.of fun i j => if i = j.2 then v j.1 else 0

lemma cap_mul [Fintype I] [Fintype P] [DecidableEq I]
    (v : P → R) (A : Matrix (P × I) J R) (i : I) (j : J) :
    (cap I v * A) i j = ∑ p, v p * A (p,i) j := by
  simp [cap, mul_apply, Fintype.sum_prod_type, ite_mul]

lemma mul_cap [Fintype J] [DecidableEq J] (A : Matrix I J R)
    (v : P → R) (i : I) (j : P × J) :
    (A * cap J v) i j = A i j.2 * v j.1 := by
  simp [cap, mul_apply, mul_ite]

lemma cap_tensor [Fintype I] [Fintype J] [Fintype P] [DecidableEq I] [DecidableEq J]
    (v : P → R) (A : Matrix P Q R) (B : Matrix I J R) :
    cap I v * (A ⊗ₖ B) = B * cap J (v ᵥ* A) := by
  ext
  rw [cap_mul, mul_cap, mul_comm (B _ _)]
  simp [Matrix.vecMul, dotProduct, Finset.sum_mul, mul_assoc]

lemma map_cap [DecidableEq I] (f : R →+* S) (v : P → R) :
    (cap I v).map f = cap I (f ∘ v) := by
  ext
  simp [cap, apply_ite f]

namespace Eps

open Polynomial

def powers (n : ℕ) (x : R) (i : Fin n) := x ^ i.val

lemma Fits.cap_through [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A : Matrix I J R[X]} {m n : ℕ} (h : Fits m n A) (x : R) :
    cap I (powers m x) * expand m n A = A.map (evalRingHom x) * cap J (powers n x) := by
  ext i ⟨t,j⟩
  rw [cap_mul, mul_cap, Matrix.map_apply]
  change _ = (A i j).eval x * x ^ t.val
  have hval := eval_eq_sum_range' (h.deg_lt i j t) x
  rw [eval_mul, eval_pow, eval_X, ← Fin.sum_univ_eq_sum_range] at hval
  rw [hval]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

end Eps

end Coeff

end OAI.NumberTheory.Transcendence.MumfordTate.B
