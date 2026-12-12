module

public import OAI.NumberTheory.Transcendence.MatrixApprox.PiKronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tensor power and infinitesimal action

Coordinate API specialized to tensor powers. Includes facts about the circle
action for a complex structure and its tensor powers. We use infinitesimal
action to express the Hodge condition; this is useful because the theta
deformation library works with Siegel subdomains cut out by rational Lie
subalgebras.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre

open Matrix MatrixApprox

variable {m k l R S : Type*}

/-! ## Tensor action -/

section

variable (n : ℕ)

/-- Tensor power. -/
def tp [CommMonoid R] (A : Matrix m k R) : Matrix (Fin n → m) (Fin n → k) R :=
  piKronecker (fun _ : Fin n => A)

theorem tp_apply [CommMonoid R] (A : Matrix m k R) (x y) :
    tp n A x y = ∏ i, A (x i) (y i) := rfl

theorem tp_transpose [CommMonoid R] (A : Matrix m k R) : tp n Aᵀ = (tp n A)ᵀ := rfl

theorem tp_conjTranspose [CommMonoid R] [StarMul R] (A : Matrix m k R) :
    tp n Aᴴ = (tp n A)ᴴ :=
  piKronecker_conjTranspose _

theorem tp_smul [CommMonoid R] (c : R) (A : Matrix m k R) :
    tp n (c • A) = c ^ n • tp n A := by
  simpa only [tp, Fintype.card_fin] using piKronecker_smul_const c (fun _ : Fin n => A)

theorem tp_map [CommMonoid R] [CommMonoid S] {F : Type*} [FunLike F R S] [MonoidHomClass F R S]
    (A : Matrix m k R) (f : F) : tp n (A.map f) = (tp n A).map f :=
  piKronecker_map _ _

theorem tp_one [DecidableEq m] [CommMonoidWithZero R] :
    tp n (1 : Matrix m m R) = 1 :=
  piKronecker_one

theorem tp_mul [CommSemiring R] [Fintype k] (A : Matrix m k R) (B : Matrix k l R) :
    tp n (A * B) = tp n A * tp n B :=
  piKronecker_mul _ _

theorem tp_piKVec [CommSemiring R] [Fintype k] (A : Matrix m k R) (v : Fin n → k → R) :
    tp n A *ᵥ piKVec v = piKVec (fun i => A *ᵥ v i) :=
  piKronecker_mulVec _ _

theorem tp_eigen [CommSemiring R] [Fintype m] {A : Matrix m m R}
    {v : Fin n → m → R} {c : Fin n → R} (h : ∀ i, A *ᵥ v i = c i • v i) :
    tp n A *ᵥ piKVec v = (∏ i, c i) • piKVec v := by
  rw [tp_piKVec, funext h, piKVec_smul]

theorem tp_isUnit [CommSemiring R] [Fintype m] [DecidableEq m] {A : Matrix m m R}
    (h : IsUnit A) : IsUnit (tp n A) :=
  isUnit_piKronecker (fun _ => h)

open scoped MatrixOrder ComplexOrder in
theorem tp_posDef [RCLike R] [Fintype m] {A : Matrix m m R} (h : A.PosDef) :
    (tp n A).PosDef := by
  classical
  have t : (tp n A).PosSemidef := by
    -- As in PosDef.kronecker.
    obtain ⟨B, e⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.posSemidef.nonneg
    rw [e, star_eq_conjTranspose, tp_mul, tp_conjTranspose]
    exact posSemidef_conjTranspose_mul_self _
  exact t.posDef_iff_isUnit.mpr (tp_isUnit n h.isUnit)

end

/-! ## Lie action -/

section

variable {n : ℕ} [CommSemiring R] [DecidableEq m]

/-- Action in a single slot. -/
def slot (i : Fin n) : Matrix m m R →ₗ[R] Matrix (Fin n → m) (Fin n → m) R :=
  piKroneckerMulti.toLinearMap (fun _ : Fin n => (1 : Matrix m m R)) i

theorem slot_apply (i : Fin n) (A : Matrix m m R) :
    slot i A = piKronecker (Function.update (fun _ => 1) i A) := rfl

theorem slot_transpose (i : Fin n) (A : Matrix m m R) :
    slot i Aᵀ = (slot i A)ᵀ := by
  simp only [slot_apply, ← piKronecker_transpose]
  congr 1
  funext j
  by_cases j = i <;> simp [*]

theorem slot_map [CommSemiring S] {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (i : Fin n) (A : Matrix m m R) (f : F) :
    slot i (A.map f) = (slot i A).map f := by
  simp only [slot_apply, ← piKronecker_map]
  congr 1
  funext j
  by_cases j = i <;> simp [*]

theorem slot_one (i : Fin n) :
    slot i (1 : Matrix m m R) = 1 := by
  rw [slot_apply, Function.update_eq_self, piKronecker_one]

variable [Fintype m]

theorem slot_mul (i : Fin n) (A B : Matrix m m R) :
    slot i (A * B) = slot i A * slot i B := by
  simp only [slot_apply, ← piKronecker_mul]
  congr 1
  funext j
  by_cases j = i <;> simp [*]

theorem slot_comm (A B : Matrix m m R) {i j : Fin n} (h : i ≠ j) :
    slot i A * slot j B = slot j B * slot i A := by
  simp only [slot_apply, ← piKronecker_mul]
  congr 1
  funext k
  by_cases k = i <;> simp [*]

theorem slot_piKVec (i : Fin n) (A : Matrix m m R) (v : Fin n → m → R) :
    slot i A *ᵥ piKVec v = piKVec (Function.update v i (A *ᵥ v i)) := by
  rw [slot_apply, piKronecker_mulVec]
  congr 1
  funext j
  by_cases j = i <;> simp [*]

theorem slot_eigen (i : Fin n) {A : Matrix m m R} {v : Fin n → m → R} {c : R}
    (h : A *ᵥ v i = c • v i) :
    slot i A *ᵥ piKVec v = c • piKVec v := by
  rw [slot_piKVec, h]
  change piKVecMulti _ = _
  rw [piKVecMulti.map_update_smul, Function.update_eq_self]
  rfl

theorem slot_mul_tp (i : Fin n) (A : Matrix m m R) (B : Matrix m k R) :
    slot i A * tp n B =
      piKronecker (Function.update (fun _ => B) i (A * B)) := by
  rw [slot_apply, tp, ← piKronecker_mul]
  congr 1
  funext j
  by_cases j = i <;> simp [*]

theorem tp_mul_slot (i : Fin n) (A : Matrix k m R) (B : Matrix m m R) :
    tp n A * slot i B =
      piKronecker (Function.update (fun _ => A) i (A * B)) := by
  rw [slot_apply, tp, ← piKronecker_mul]
  congr 1
  funext j
  by_cases j = i <;> simp [*]

end

/-- Infinitesimal action on tensor powers. -/
def dtp [CommSemiring R] [DecidableEq m] (n : ℕ) :
    Matrix m m R →ₗ[R] Matrix (Fin n → m) (Fin n → m) R :=
  ∑ i : Fin n, slot i

section

variable (n : ℕ) [CommSemiring R] [DecidableEq m]

theorem dtp_apply (A : Matrix m m R) :
    dtp n A = ∑ i : Fin n, slot i A := by rw [dtp, LinearMap.sum_apply]

theorem dtp_map [CommSemiring S] {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (A : Matrix m m R) (f : F) :
    dtp n (A.map f) = (dtp n A).map f := by
  ext
  simp only [dtp_apply, slot_map, Matrix.map_apply, Matrix.sum_apply, map_sum]

theorem dtp_transpose (A : Matrix m m R) :
    dtp n Aᵀ = (dtp n A)ᵀ := by
  simp only [dtp_apply, slot_transpose, transpose_sum]

theorem dtp_one : dtp n (1 : Matrix m m R) = n • (1 : Matrix _ _ R) := by
  simp [dtp_apply, slot_one]

variable [Fintype m]

theorem dtp_eigen {A : Matrix m m R} {v : Fin n → m → R} {c : Fin n → R}
    (h : ∀ i, A *ᵥ v i = c i • v i) :
    dtp n A *ᵥ piKVec v = (∑ i, c i) • piKVec v := by
  rw [dtp_apply, Matrix.sum_mulVec, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => slot_eigen i (h i)

theorem dtp_intertwine [Fintype k] [DecidableEq k]
    {A : Matrix m k R} {X : Matrix k k R} {Y : Matrix m m R} (h : A * X = Y * A) :
    tp n A * dtp n X = dtp n Y * tp n A := by
  simp only [dtp_apply, Matrix.mul_sum, Matrix.sum_mul, tp_mul_slot, slot_mul_tp, h]

end

section

variable (n : ℕ) [CommRing R] [Fintype m] [DecidableEq m]

theorem dtp_bracket (A B : Matrix m m R) :
    dtp n (A * B - B * A) = dtp n A * dtp n B - dtp n B * dtp n A := by
  rw [dtp_apply, dtp_apply n A, Matrix.sum_mul, Matrix.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [dtp_apply, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single i]
  · rw [map_sub, slot_mul, slot_mul]
  · intro j _ h
    rw [slot_comm B A h, sub_self]
  · simp

theorem dtp_skew {A J : Matrix m m R} (h : A * J = -(Jᵀ * A)) :
    tp n A * dtp n J = -((dtp n J)ᵀ * tp n A) := by
  rw [← Matrix.neg_mul] at h
  rw [dtp_intertwine n h, map_neg, dtp_transpose, Matrix.neg_mul]

end

/-! ## Tensor square as matrix -/

section

variable [CommSemiring R]

/-- Square matrix regarded as a tensor-square vector. -/
def vec2 : Matrix m m R →ₗ[R] ((Fin 2 → m) → R) where
  toFun X i := X (i 0) (i 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem vec2_apply (X : Matrix m m R) (i) :
    vec2 X i = X (i 0) (i 1) := rfl

theorem vec2_injective : Function.Injective (vec2 (m := m) (R := R)) := by
  intro X Y h
  ext i j
  exact congrFun h ![i,j]

variable [Fintype m]

theorem piKronecker_vec2 (A : Fin 2 → Matrix k m R) (X : Matrix m m R) :
    piKronecker A *ᵥ vec2 X = vec2 (A 0 * X * (A 1)ᵀ) := by
  let e := (finTwoArrowEquiv m).trans (Equiv.prodComm ..)
  let e' := (finTwoArrowEquiv k).trans (Equiv.prodComm ..)
  have K : piKronecker A =
      (kroneckerMap (· * ·) (A 1) (A 0)).submatrix e' e := by
    ext
    rw [piKronecker_apply, Fin.prod_univ_two, mul_comm]
    rfl
  rw [K, submatrix_mulVec_equiv,
    show vec2 X ∘ e.symm = X.vec by change (X.vec ∘ e) ∘ e.symm = _; simp [Function.comp_assoc],
    kronecker_mulVec_vec]
  rfl

theorem tp_vec2 (A : Matrix k m R) (X : Matrix m m R) :
    tp 2 A *ᵥ vec2 X = vec2 (A * X * Aᵀ) :=
  piKronecker_vec2 _ _

theorem dtp_vec2 [DecidableEq m] (A X : Matrix m m R) :
    dtp 2 A *ᵥ vec2 X = vec2 (A * X + X * Aᵀ) := by
  simp [dtp_apply, Fin.sum_univ_two, add_mulVec, slot_apply, piKronecker_vec2]

end

/-! ## Flow of a complex structure -/

section

variable {n : ℕ} [DecidableEq m]

/-- Rotation generated by a complex structure. -/
def rot (J : Matrix m m ℂ) (t : ℝ) : Matrix m m ℂ :=
  (Real.cos t : ℂ) • (1 : Matrix m m ℂ) + (Real.sin t : ℂ) • J

theorem rot_zero (J : Matrix m m ℂ) : rot J 0 = 1 := by simp [rot]

theorem rot_quarter (J : Matrix m m ℂ) : rot J (Real.pi / 2) = J := by simp [rot]

variable [Fintype m] {J : Matrix m m ℂ}

private theorem rot_deriv (hJ : J * J = -1) (t : ℝ) (i j) :
    HasDerivAt (fun s => rot J s i j) ((rot J t * J) i j) t := by
  unfold rot
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hJ, Matrix.one_mul,
    add_comm, smul_neg, ← neg_smul, ← Complex.ofReal_neg]
  exact ((Real.hasDerivAt_cos t).ofReal_comp.mul_const _).add
    ((Real.hasDerivAt_sin t).ofReal_comp.mul_const _)

private theorem tp_rot_deriv (hJ : J * J = -1) (t : ℝ) (i j : Fin n → m) :
    HasDerivAt (fun s => tp n (rot J s) i j) ((tp n (rot J t) * dtp n J) i j) t := by
  refine (HasDerivAt.fun_finsetProd (u := Finset.univ)
    (fun a _ => rot_deriv hJ t (i a) (j a))).congr_deriv ?_
  rw [dtp_apply, Matrix.mul_sum, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro a ha
  rw [smul_eq_mul, tp_mul_slot, piKronecker_apply]
  conv => rhs; rw [← Finset.prod_erase_mul _ _ ha, Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun b hb => by
    rw [Function.update_of_ne (Finset.mem_erase.mp hb).1]

private theorem tp_rot_mulVec_deriv (hJ : J * J = -1) (x : (Fin n → m) → ℂ) (t : ℝ) (i) :
    HasDerivAt (fun s => (tp n (rot J s) *ᵥ x) i)
      ((tp n (rot J t) *ᵥ dtp n J *ᵥ x) i) t := by
  rw [mulVec_mulVec]
  exact HasDerivAt.fun_sum (fun j _ => (tp_rot_deriv hJ t i j).mul_const _)

/-- Fixed type in the infinitesimal sense gives the corresponding character
for rotations. -/
theorem tp_rot_eigen (hJ : J * J = -1) {x : (Fin n → m) → ℂ} {z : ℂ}
    (hx : dtp n J *ᵥ x = z • x) (t : ℝ) :
    tp n (rot J t) *ᵥ x = Complex.exp (t * z) • x := by
  funext i
  let f (s : ℝ) := Complex.exp (-(s * z)) * ((tp n (rot J s) *ᵥ x) i)
  have d (s) : HasDerivAt f 0 s := by
    refine ((((hasDerivAt_id' s).ofReal_comp.mul_const z).neg.cexp).mul
      (tp_rot_mulVec_deriv hJ x s i)).congr_deriv ?_
    rw [hx, mulVec_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_one]
    ring
  have h : f t = x i := by
    rw [is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) t 0]
    simp [f, rot_zero, tp_one]
  unfold f at h
  rw [Pi.smul_apply, smul_eq_mul, ← h, Complex.exp_neg,
    mul_inv_cancel_left₀ (Complex.exp_ne_zero _)]

theorem tp_quarter_eigen (hJ : J * J = -1) {x : (Fin n → m) → ℂ} {z : ℂ}
    (hx : dtp n J *ᵥ x = z • x) :
    tp n J *ᵥ x = Complex.exp (↑(Real.pi / 2 : ℝ) * z) • x := by
  simpa only [rot_quarter] using tp_rot_eigen hJ hx (Real.pi / 2)

/-- Skew invariance forces opposite types. -/
theorem dtp_opposite {P : Matrix m m ℂ} (hs : P * J = -(Jᵀ * P))
    {x y : (Fin n → m) → ℂ} {z w : ℂ}
    (hx : dtp n J *ᵥ x = z • x) (hy : dtp n J *ᵥ y = w • y)
    (hne : x ⬝ᵥ tp n P *ᵥ y ≠ 0) : w = -z := by
  apply mul_right_cancel₀ hne
  rw [← smul_eq_mul w, ← dotProduct_smul, ← mulVec_smul, ← hy,
    mulVec_mulVec, dtp_skew n hs, neg_mulVec, ← mulVec_mulVec, dotProduct_neg,
    dotProduct_mulVec x (dtp n J)ᵀ, vecMul_transpose, hx, smul_dotProduct,
    smul_eq_mul, neg_mul]

open scoped ComplexOrder

/-- A real line preserved by rotations is invariant pointwise at
the infinitesimal level. We give the argument in a polarized setting. -/
theorem dtp_zero_of_line (hJ : J * J = -1) {P : Matrix m m ℂ}
    (hs : P * J = -(Jᵀ * P)) (hp : (P * J).PosDef)
    {x : (Fin n → m) → ℂ} (hx : star x = x)
    (h : ∀ t, ∃ c : ℂ, tp n (rot J t) *ᵥ x = c • x) :
    dtp n J *ᵥ x = 0 := by
  by_cases hx0 : x = 0
  · simp [hx0]
  obtain ⟨z, hz⟩ : ∃ z : ℂ, dtp n J *ᵥ x = z • x := by
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := not_forall.mp (mt funext hx0)
    use (dtp n J *ᵥ x) i / x i
    funext j
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi]
    let f (t : ℝ) := tp n (rot J t) *ᵥ x
    have d (i j) :
        HasDerivAt (fun t => f t i * x j) ((dtp n J *ᵥ x) i * x j) 0 := by
      simpa only [rot_zero, tp_one, one_mulVec] using
        (tp_rot_mulVec_deriv hJ x 0 i).mul_const (x j)
    apply (d j i).unique
    exact (d i j).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
      obtain ⟨c, hc⟩ := h t
      simp only [f, hc, Pi.smul_apply, smul_eq_mul, mul_right_comm])
  have pair := ((tp_posDef n hp).dotProduct_mulVec_pos hx0).ne'
  rw [hx, tp_mul, ← mulVec_mulVec, tp_quarter_eigen hJ hz, mulVec_smul, dotProduct_smul] at pair
  have := dtp_opposite hs hz hz (right_ne_zero_of_smul pair)
  rw [hz, show z = 0 by linear_combination this / 2, zero_smul]

end

/-! ## Pairings -/

section

variable {n : ℕ} [CommSemiring R] [Fintype m]

theorem tp_pair {P A : Matrix m m R} {c : R} (h : Aᵀ * P * A = c • P)
    (x y : (Fin n → m) → R) :
    (tp n A *ᵥ x) ⬝ᵥ tp n P *ᵥ tp n A *ᵥ y =
      c ^ n * (x ⬝ᵥ tp n P *ᵥ y) := by
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
    ← tp_transpose, ← tp_mul, ← tp_mul, h, tp_smul, smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- Test tensors via pairing with a spanning set. -/
theorem tp_pair_ext [DecidableEq m] {P : Matrix m m R} (hP : IsUnit P)
    {s : Set (m → R)} (hs : Submodule.span R s = ⊤)
    {x y : (Fin n → m) → R}
    (h : ∀ v, (∀ i, v i ∈ s) →
      x ⬝ᵥ tp n P *ᵥ piKVec v = y ⬝ᵥ tp n P *ᵥ piKVec v) : x = y := by
  simp only [dotProduct_mulVec] at h
  have e : dotProductBilin R R (x ᵥ* tp n P) = dotProductBilin R R (y ᵥ* tp n P) := by
    apply piKVecLift.symm.injective
    refine MultilinearMap.ext_of_span_eq_top (g := fun {_} (a : s) => a.val) ?_ ?_
    · intro i
      rwa [Subtype.range_val]
    · intro v
      rw [piKVecLift_symm_apply, piKVecLift_symm_apply]
      exact h _ (fun i => (v i).prop)
  apply vecMul_injective_of_isUnit (tp_isUnit n hP)
  funext i
  simpa [dotProduct_single] using LinearMap.congr_fun e (Pi.single i 1)

end

end OAI.NumberTheory.Transcendence.MixedTate.Andre
