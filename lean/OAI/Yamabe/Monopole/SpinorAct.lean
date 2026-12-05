module
public import OAI.Yamabe.Monopole.SpinorScalar
public import OAI.Yamabe.Monopole.GaugeAlgebra
import Mathlib.Tactic.FinCases

namespace OAI

/-!
The infinitesimal gauge action on spinors is given by skew-Hermitian operators.
-/

public noncomputable section
namespace Yamabe.Monopole.Spinor

open scoped Quaternion Matrix ComplexConjugate

/-! ## Matrix helpers -/

abbrev Mat := Matrix Weight Weight ℂ

private def mulVec (A : Mat) : Spinor →L[ℝ] Spinor := by
  refine LinearMap.toContinuousLinearMap
    ⟨⟨fun v => mk fun i => ∑ k, A i k * v k, ?_⟩, ?_⟩
  · intro v w; ext i : 1; simp [mul_add, Finset.sum_add_distrib]
  · intro r v; ext i : 1; simp [-Fintype.sum_sum_type, Finset.mul_sum, mul_left_comm]

private theorem mv (A : Mat) (v : Spinor) (i : Weight) :
    mulVec A v i = ∑ k, A i k * v k := mk_apply ..

def operator : Mat →ₗ[ℝ] Spinor →L[ℝ] Spinor where
  toFun := mulVec
  map_add' A B := by ext v i : 2; simp [mv, add_mul, Finset.sum_add_distrib]
  map_smul' r A := by ext v i : 2; simp [-Fintype.sum_sum_type, mv, mul_assoc, Finset.mul_sum]

theorem operator_apply (A : Mat) (v : Spinor) (i : Weight) :
    operator A v i = ∑ k, A i k * v k := mv ..

theorem operator_smul (A : Mat) (z : ℂ) (v : Spinor) :
    operator A (z • v) = z • operator A v := by
  ext i : 1; simp [-Fintype.sum_sum_type, operator_apply, Finset.mul_sum, mul_left_comm]

theorem inner_operator (A : Mat) (v w : Spinor) :
    inner ℂ (operator A v) w = inner ℂ v (operator Aᴴ w) := by
  simp only [inner_eq, operator_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [mul_assoc, mul_left_comm]

@[expose] def CommutesJ (A : Mat) : Prop :=
  ∀ v : Spinor, operator A (j v) = j (operator A v)

theorem commutesJ_of {A : Mat}
    (h : ∀ i k, A i k * jSign k = jSign i * conj (A i.flip k.flip)) :
    CommutesJ A := by
  have hflip : ∀ i : Weight, i.flip.flip = i := by
    rintro (⟨a,b,c⟩ | ⟨a,b,c⟩) <;> simp [Weight.flip]
  intro v
  ext i : 1
  rw [operator_apply, j_apply, operator_apply, map_sum, Finset.mul_sum]
  apply Fintype.sum_equiv ⟨Weight.flip, Weight.flip, hflip, hflip⟩
  intro k
  rw [j_apply, ← mul_assoc, h, mul_assoc, ← map_mul]
  rfl

theorem CommutesJ.add {A B : Mat} (h : CommutesJ A) (h' : CommutesJ B) : CommutesJ (A+B) := by
  intro v
  rw [map_add, _root_.add_apply, _root_.add_apply, h v, h' v, map_add]

abbrev M₂ := Matrix (Fin 2) (Fin 2) ℂ
abbrev M₃ := Matrix (Fin 3) (Fin 3) ℂ

/-- Tensor product on both summands. -/
@[expose] def tensor (A B C : M₂) (S : M₃) (D : M₂) : Mat :=
  Matrix.of fun
    | .inl (a,b,c), .inl (u,v,w) => A a u * B b v * C c w
    | .inr (a,b,d), .inr (u,v,w) => A a u * S b v * D d w
    | _, _ => 0

@[expose] def FlipReal {n : ℕ} (s : Fin n → ℂ) (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ i k, A i k * s k = s i * conj (A i.rev k.rev)

theorem flipReal_one {n : ℕ} (s : Fin n → ℂ) : FlipReal s 1 := by
  intro i k
  by_cases h : i = k <;> simp [Matrix.one_apply, h]

theorem commutesJ_tensor {A B C : M₂} {S : M₃} {D : M₂}
    (hA : FlipReal ![1,-1] A) (hB : FlipReal ![1,-1] B)
    (hC : FlipReal ![1,-1] C) (hS : FlipReal ![1,-1,1] S)
    (hD : FlipReal (fun _ => 1) D) :
    CommutesJ (tensor A B C S D) := by
  apply commutesJ_of
  rintro (⟨a,b,c⟩ | ⟨a,b,d⟩) (⟨u,v,w⟩ | ⟨u,v,w⟩) <;>
    simp only [tensor, Matrix.of_apply, jSign, Weight.flip, zero_mul, map_zero, mul_zero,
      neg_mul, mul_neg, neg_zero, neg_inj, map_mul]
  · rw [mul_mul_mul_comm, mul_mul_mul_comm (A _ _), hA, hB, hC]
    ac_rfl
  · have h : D d w = conj (D d.rev w.rev) := by simpa using hD d w
    rw [h, mul_right_comm, mul_mul_mul_comm (A _ _), hA, hS]
    ac_rfl

theorem tensor_adjoint (A B C : M₂) (S : M₃) (D : M₂) :
    (tensor A B C S D)ᴴ = tensor Aᴴ Bᴴ Cᴴ Sᴴ Dᴴ := by
  apply Matrix.ext
  rintro (⟨a,b,c⟩ | ⟨a,b,d⟩) (⟨u,v,w⟩ | ⟨u,v,w⟩) <;> simp [tensor]

/-! ## Lie action matrices -/

@[expose] def upper (r : Fin 3) (x : GaugeAlgebra) : ℂ :=
  x (.inl (r,2)) + Complex.I * x (.inl (r,1))

@[expose] def cart (r : Fin 3) (x : GaugeAlgebra) : ℂ :=
  Complex.I * x (.inl (r,0))

@[expose] def doubleMat (r : Fin 3) (x : GaugeAlgebra) : M₂ :=
  !![cart r x, upper r x; -conj (upper r x), -(cart r x)]

@[expose] def tripMat (x : GaugeAlgebra) : M₃ :=
  let g := Real.sqrt 2 * upper 1 x
  !![2 * cart 1 x, g, 0;
     -conj g, 0, g;
     0, -conj g, -(2 * cart 1 x)]

@[expose] def charge (x : GaugeAlgebra) : Fin 2 → ℂ :=
  ![Complex.I * x (.inr ()), -(Complex.I * x (.inr ()))]

@[expose] def chargeMat (x : GaugeAlgebra) : M₂ := Matrix.diagonal (charge x)

@[expose] def infMat (x : GaugeAlgebra) : Mat :=
  tensor (doubleMat 0 x) 1 1 1 1 +
  tensor 1 (doubleMat 1 x) 1 (tripMat x) 1 +
  tensor 1 1 (doubleMat 2 x) 1 (chargeMat x)

private theorem doubleMat_linearization (r : Fin 3) (c : ℝ) (x y : GaugeAlgebra) :
    doubleMat r (c • x + y) = c • doubleMat r x + doubleMat r y := by
  apply Matrix.ext; intro i k
  fin_cases i <;> fin_cases k <;> simp [doubleMat, cart, upper] <;> ring

private theorem doubleMat_flip (r : Fin 3) (x : GaugeAlgebra) : FlipReal ![1,-1] (doubleMat r x) := by
  intro i k
  fin_cases i <;> fin_cases k <;> simp [doubleMat, cart]

private theorem doubleMat_adj (r : Fin 3) (x : GaugeAlgebra) : (doubleMat r x)ᴴ = -doubleMat r x := by
  apply Matrix.ext; intro i k
  fin_cases i <;> fin_cases k <;> simp [doubleMat, cart]

private theorem tripMat_linearization (c : ℝ) (x y : GaugeAlgebra) :
    tripMat (c • x + y) = c • tripMat x + tripMat y := by
  apply Matrix.ext; intro i k
  fin_cases i <;> fin_cases k <;> simp [tripMat, cart, upper] <;> ring

private theorem tripMat_flip (x : GaugeAlgebra) : FlipReal ![1,-1,1] (tripMat x) := by
  intro i k
  fin_cases i <;> fin_cases k <;> simp [tripMat, cart, map_ofNat]

private theorem tripMat_adj (x : GaugeAlgebra) : (tripMat x)ᴴ = -tripMat x := by
  apply Matrix.ext; intro i k
  fin_cases i <;> fin_cases k <;> simp [tripMat, cart]

private theorem chargeMat_linearization (c : ℝ) (x y : GaugeAlgebra) :
    chargeMat (c • x + y) = c • chargeMat x + chargeMat y := by
  apply Matrix.ext; intro i k
  fin_cases i <;> fin_cases k <;> simp [chargeMat, charge] <;> ring

private theorem chargeMat_flip (x : GaugeAlgebra) : FlipReal (fun _ => 1) (chargeMat x) := by
  intro i k
  fin_cases i <;> fin_cases k <;> simp [chargeMat, charge]

private theorem chargeMat_adj (x : GaugeAlgebra) : (chargeMat x)ᴴ = -chargeMat x := by
  apply Matrix.ext; intro i k
  fin_cases i <;> fin_cases k <;> simp [chargeMat, charge]

section
variable (A B C : M₂) (S : M₃) (D : M₂)

@[simp] theorem tensor_ll (i k) :
    tensor A B C S D (.inl i) (.inl k) = A i.1 k.1 * B i.2.1 k.2.1 * C i.2.2 k.2.2 := rfl

@[simp] theorem tensor_rr (i k) :
    tensor A B C S D (.inr i) (.inr k) = A i.1 k.1 * S i.2.1 k.2.1 * D i.2.2 k.2.2 := rfl

@[simp] theorem tensor_lr (i k) :
    tensor A B C S D (.inl i) (.inr k) = 0 := rfl

@[simp] theorem tensor_rl (i k) :
    tensor A B C S D (.inr i) (.inl k) = 0 := rfl

end

private theorem infMat_linearization (c : ℝ) (x y : GaugeAlgebra) :
    infMat (c • x + y) = c • infMat x + infMat y := by
  unfold infMat
  rw [doubleMat_linearization, doubleMat_linearization, doubleMat_linearization, tripMat_linearization, chargeMat_linearization]
  apply Matrix.ext
  rintro (⟨a,b,c'⟩ | ⟨a,b,d⟩) (⟨u,v,w⟩ | ⟨u,v,w⟩) <;>
    simp <;> ring

private theorem infMat_commutesJ (x : GaugeAlgebra) : CommutesJ (infMat x) :=
  ((commutesJ_tensor (doubleMat_flip _ x) (flipReal_one _) (flipReal_one _) (flipReal_one _)
    (flipReal_one _)).add (commutesJ_tensor (flipReal_one _) (doubleMat_flip _ x)
    (flipReal_one _) (tripMat_flip x) (flipReal_one _))).add
    (commutesJ_tensor (flipReal_one _) (flipReal_one _) (doubleMat_flip _ x)
      (flipReal_one _) (chargeMat_flip x))

private theorem infMat_adj (x : GaugeAlgebra) : (infMat x)ᴴ = -infMat x := by
  simp only [infMat, Matrix.conjTranspose_add, tensor_adjoint, Matrix.conjTranspose_one,
    doubleMat_adj, tripMat_adj, chargeMat_adj]
  apply Matrix.ext
  rintro (⟨a,b,c⟩ | ⟨a,b,d⟩) (⟨u,v,w⟩ | ⟨u,v,w⟩) <;>
    simp <;> abel

private theorem infMat_add (x y : GaugeAlgebra) : infMat (x+y) = infMat x + infMat y := by
  simpa only [one_smul] using infMat_linearization 1 x y

/-- The skew infinitesimal gauge action. -/
def act : GaugeAlgebra →L[ℝ] Spinor →L[ℝ] Spinor := by
  refine LinearMap.toContinuousLinearMap (operator.comp (⟨⟨infMat,infMat_add⟩,?_⟩ : GaugeAlgebra →ₗ[ℝ] Mat))
  intro c x
  exact add_right_cancel ((infMat_add (c • x) 0).symm.trans (infMat_linearization _ _ _))

theorem act_def (x : GaugeAlgebra) : act x = operator (infMat x) := by rfl

theorem act_inl (x : GaugeAlgebra) (v : Spinor) (a b c) :
    act x v (.inl (a,b,c)) =
      (∑ i, doubleMat 0 x a i * v (.inl (i,b,c))) +
      (∑ i, doubleMat 1 x b i * v (.inl (a,i,c))) +
      (∑ i, doubleMat 2 x c i * v (.inl (a,b,i))) := by
  simp [act_def, operator_apply, infMat, Fintype.sum_prod_type, Matrix.one_apply]

theorem act_inr (x : GaugeAlgebra) (v : Spinor) (a b d) :
    act x v (.inr (a,b,d)) =
      (∑ i, doubleMat 0 x a i * v (.inr (i,b,d))) +
      (∑ i, tripMat x b i * v (.inr (a,i,d))) +
      charge x d * v (.inr (a,b,d)) := by
  simp [act_def, operator_apply, infMat, Fintype.sum_prod_type, Matrix.one_apply, chargeMat,
    Matrix.diagonal_apply]

theorem act_smul (x : GaugeAlgebra) (z : ℂ) (v : Spinor) : act x (z • v) = z • act x v :=
  operator_smul ..

theorem act_j (x : GaugeAlgebra) (v : Spinor) : act x (j v) = j (act x v) := infMat_commutesJ x v

theorem act_scalar (x : GaugeAlgebra) (q : ℍ) (v : Spinor) :
    act x (scalar q v) = scalar q (act x v) := by
  rw [scalar_def, map_add, act_smul, act_smul, act_j, scalar_def]

theorem inner_act (x : GaugeAlgebra) (v w : Spinor) :
    inner ℂ (act x v) w = -inner ℂ v (act x w) := by
  rw [act_def, inner_operator, infMat_adj, map_neg, _root_.neg_apply, inner_neg_right]

theorem real_inner_act (x : GaugeAlgebra) (v w : Spinor) :
    inner ℝ (act x v) w = -inner ℝ v (act x w) := by
  rw [real_inner_eq, inner_act, Complex.neg_re, real_inner_eq]

theorem omega_act (x : GaugeAlgebra) (v w : Spinor) :
    omega (act x v) w = -omega v (act x w) := by
  rw [omega_def, ← act_j, inner_act, omega_def]

theorem omega_act_symm (x : GaugeAlgebra) (v w : Spinor) :
    omega v (act x w) = omega w (act x v) := by
  rw [omega_skew, omega_act, neg_neg]

theorem act_tri (x : GaugeAlgebra) (v : Spinor) :
    act x (tri v) = tri (act x v) := by
  ext w : 1
  rcases w with ⟨a,b,c⟩ | ⟨a,b,d⟩
  · simp [act_inl]
  · simp [act_inr]

theorem act_charged (x : GaugeAlgebra) (v : Spinor) :
    act x (charged v) = charged (act x v) := by
  ext w : 1
  rcases w with ⟨a,b,c⟩ | ⟨a,b,d⟩
  · simp [act_inl]
  · simp [act_inr]

theorem act_plus (x : GaugeAlgebra) (v : Spinor) :
    act x (plus v) = plus (act x v) := by
  ext w : 1
  rcases w with ⟨a,b,c⟩ | ⟨a,b,d⟩
  · simp [act_inl]
  · fin_cases d <;> simp [act_inr]

theorem act_minus (x : GaugeAlgebra) (v : Spinor) :
    act x (minus v) = minus (act x v) := by
  ext w : 1
  rcases w with ⟨a,b,c⟩ | ⟨a,b,d⟩
  · simp [act_inl]
  · fin_cases d <;> simp [act_inr]

/-- Hermitian gauge action. A generator `T` in the paper denotes `iT` in `act`. -/
def herm : GaugeAlgebra →L[ℝ] Spinor →L[ℝ] Spinor := (-Complex.I) • act

theorem herm_def (x : GaugeAlgebra) (v : Spinor) :
    herm x v = (-Complex.I) • act x v := by rfl

theorem act_eq (x : GaugeAlgebra) (v : Spinor) :
    act x v = Complex.I • herm x v := by
  rw [herm_def, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]

theorem inner_herm (x : GaugeAlgebra) (v w : Spinor) :
    inner ℂ (herm x v) w = inner ℂ v (herm x w) := by
  simp [herm_def, inner_act, inner_smul_left, inner_smul_right]

theorem real_inner_herm (x : GaugeAlgebra) (v w : Spinor) :
    inner ℝ (herm x v) w = inner ℝ v (herm x w) := by
  rw [real_inner_eq, inner_herm, real_inner_eq]

theorem herm_smul (x : GaugeAlgebra) (z : ℂ) (v : Spinor) :
    herm x (z • v) = z • herm x v := by
  simp only [herm_def, act_smul, smul_comm _ z]

theorem herm_j (x : GaugeAlgebra) (v : Spinor) : herm x (j v) = -j (herm x v) := by
  simp [herm_def, act_j]

theorem herm_tri (x : GaugeAlgebra) (v : Spinor) :
    herm x (tri v) = tri (herm x v) := by
  rw [herm_def, act_tri, herm_def, tri_smul]

theorem herm_charged (x : GaugeAlgebra) (v : Spinor) :
    herm x (charged v) = charged (herm x v) := by
  rw [herm_def, act_charged, herm_def, charged_smul]

theorem herm_plus (x : GaugeAlgebra) (v : Spinor) :
    herm x (plus v) = plus (herm x v) := by
  rw [herm_def, act_plus, herm_def, plus_smul]

theorem herm_minus (x : GaugeAlgebra) (v : Spinor) :
    herm x (minus v) = minus (herm x v) := by
  rw [herm_def, act_minus, herm_def, minus_smul]

end Yamabe.Monopole.Spinor

end

end OAI
