module

public import OAI.NumberTheory.ABC.Transport.HermiteMatrix
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import OAI.NumberTheory.Transcendence.Tensor.Dual.SplitPowerEval

/-!
# Hermite transport matrix with the shift written as a fraction

For a shift `t = x / y`, use the Hermite matrix from WJ multiplied by
`y^(m*ν)`. (As there, relative to Main we also have independent mixing
of the columns at each node.) We define our matrix formally in terms of
`x,y`, as the entries use basis polynomials which factor linearly:

  * For column `j` the WJ fundamental polynomial has a product with
    `ν` factors `X-node` at each node except the column's own node;
    there only as many factors as the column's order. Pad with factors
    `1` there.
  * For each row/column pair, shift each factor by `t + row.node` and
    multiply it by `y`. The resulting linear and constant coefficients
    are expressed as `slope` and `intercept` in `x,y`. Extracting
    one coefficient from the product gives us the matrix entry. Thus
    we have a `splitPower` per entry for which we reuse archimedean estimates.

In particular, this works over the ring of integers. And, to establish
the identity between the matrices, we only need the relation `y * t = x`
(which persists upon reduction), no actual division.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite

open Polynomial OAI.NumberTheory.ABC.Transport.Hermite OAI.NumberTheory.Transcendence.Tensor.Dual

variable {m ν : ℕ} {R T : Type*} [CommRing R] [CommRing T]

private def baseFactor (R : Type*) [CommRing R] (j k : Slot m ν) : R[X] :=
  if k.1 ≠ j.1 ∨ k.2 < j.2 then X - C (k.1.val : R) else 1

private lemma fundamental_eq (j : Slot m ν) :
    fundamental R j = ∏ k, baseFactor R j k := by
  rw [Fintype.prod_prod_type, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j.1)]
  unfold fundamental
  refine congrArg₂ _ ?_ (Finset.prod_congr rfl fun k hk => ?_)
  · have h : Finset.univ.filter (· < j.2) = Finset.Iio j.2 := by ext; simp
    simp [baseFactor, ← Finset.prod_filter, h]
  · simp [baseFactor, (Finset.mem_erase.mp hk).1]

private def intercept (x y : R) (i j k : Slot m ν) : R :=
  if k.1 ≠ j.1 ∨ k.2 < j.2 then x + y * (i.1.val - (k.1.val : R)) else y

private def slope (y : R) (j k : Slot m ν) : R :=
  if k.1 ≠ j.1 ∨ k.2 < j.2 then y else 0

private lemma factor (i j k : Slot m ν) (y t : R) :
    C (intercept (y * t) y i j k) + X * C (slope y j k) =
      C y * taylorAlgHom (t + i.1.val) (baseFactor R j k) := by
  unfold intercept slope baseFactor
  split
  · rw [taylorAlgHom_apply, _root_.map_sub, taylor_X, taylor_C]
    simp only [_root_.map_add, _root_.map_sub, _root_.map_mul]
    ring
  · simp

/-- Denominator-cleared Hermite matrix for shift with numerator `x`, denominator `y`. -/
public def cleared (x y : R) : Matrix (Slot m ν) (Slot m ν) R :=
  .of fun i j => splitPower (m * ν) i.2.val (intercept x y i j)
    (slope y j) finProdFinEquiv.symm

public lemma map_cleared (f : R →+* T) (x y : R) :
    (cleared (m := m) (ν := ν) x y).map f = cleared (f x) (f y) := by
  ext i j
  have hl : f ∘ intercept x y i j = intercept (f x) (f y) i j := by
    funext k
    simp [intercept, apply_ite f]
  have hr : f ∘ slope y j = slope (f y) j := by
    funext k
    simp [slope, apply_ite f]
  rw [Matrix.map_apply, cleared, cleared, Matrix.of_apply, Matrix.of_apply, map_splitPower,
    hl, hr]

public lemma cleared_eq {x y t : R} (h : y * t = x) :
    cleared (m := m) (ν := ν) x y = (y ^ (m * ν)) • matrix t := by
  subst x
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, matrix, Matrix.of_apply, sample_apply, cleared,
    Matrix.of_apply, splitPower,
    Equiv.prod_comp _ (fun k => C (intercept (y * t) y i j k) + X * C (slope y j k))]
  simp_rw [factor]
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← _root_.map_prod, ← fundamental_eq,
    taylorAlgHom_apply, ← _root_.map_pow, coeff_C_mul]
  simp [Slot]

open NumberField
variable {K : Type} [Field K]

public lemma det_cleared_ne [CharZero K] (x y : 𝓞 K) (hy : y ≠ 0) :
    (cleared (m := m) (ν := ν) x y).det ≠ 0 := by
  let f := algebraMap (𝓞 K) K
  have hn : f y ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hy
  have h : f y * (f x / f y) = f x := mul_div_cancel₀ _ hn
  intro he
  have hz := congrArg f he
  rw [f.map_det, map_zero] at hz
  change ((cleared (m := m) (ν := ν) x y).map f).det = 0 at hz
  rw [map_cleared, cleared_eq h, Matrix.det_smul] at hz
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hn))
    (det_ne_zero (fun _ _ e => Fin.ext (Nat.cast_injective e)) _) hz

variable {H : ℝ}

private lemma node_bound (i j : Fin m) :
    ‖(i.val : ℂ) - j.val‖ ≤ (m : ℝ) := by
  have b (k : Fin m) : (k.val : ℝ) < m := by exact_mod_cast k.isLt
  have n (k : Fin m) : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith only [n i, b j], by linarith only [n j, b i]⟩

private lemma entry_bound (x y : ℂ) (hx : ‖x‖ ≤ Real.exp H) (hy : ‖y‖ ≤ Real.exp H)
    (i j : Slot m ν) :
    ‖cleared x y i j‖ ≤ ((2 + m) * Real.exp H * 2) ^ (m * ν) := by
  let A := (2 + m) * Real.exp H
  have ha : 0 < A := by unfold A; positivity
  let B := Real.logb 2 A
  have e : (2 : ℝ)^B = A := Real.rpow_logb (by norm_num) (by norm_num) ha
  have by' : ‖y‖ ≤ A :=
    hy.trans (le_mul_of_one_le_left (by positivity)
      (by linarith only [Nat.cast_nonneg (α := ℝ) m]))
  refine (norm_splitPower_le_bits (a := intercept x y i j) (b := slope y j) (B := B)
    ?_ ?_ _ _).trans ?_
  · intro k
    rw [e, intercept]
    split
    · refine (norm_add_le ..).trans ?_
      rw [norm_mul]
      refine (add_le_add hx
        (mul_le_mul hy (node_bound ..) (norm_nonneg _) (by positivity))).trans ?_
      dsimp [A]
      linarith only [Real.exp_pos H]
    · exact by'
  · intro k
    rw [e, slope]
    split
    · exact by'
    · simpa using ha.le
  · rw [Real.rpow_mul_natCast (by norm_num), Real.rpow_add (by norm_num), Real.rpow_one, e]

public lemma row_cleared (x y : 𝓞 K) (hH : 0 ≤ H)
    (h : ∀ v : InfinitePlace K, v x ≤ Real.exp H ∧ v y ≤ Real.exp H) :
    RowCost K (cleared (m := m) (ν := ν) x y) (10 * m * ν * (Real.log (2 + m) + H)) := by
  intro v i
  let A := (2 + m) * Real.exp H
  have ha : 2 ≤ A :=
    (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp hH))
  have unit (j : Slot m ν) : v (cleared x y i j : 𝓞 K) ≤ (A * 2) ^ (m * ν) := by
    let f := v.embedding.comp (algebraMap (𝓞 K) K)
    rw [← v.norm_embedding_eq]
    change ‖(cleared x y).map f i j‖ ≤ _
    rw [map_cleared]
    apply entry_bound
    · exact (v.norm_embedding_eq _).trans_le (h v).1
    · exact (v.norm_embedding_eq _).trans_le (h v).2
  refine (Finset.sum_le_sum fun j _ => unit j).trans ?_
  have size : ↑(m * ν) ≤ A ^ (m * ν) := by
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) ha _)
    exact_mod_cast (Nat.lt_two_pow_self (n := m * ν)).le
  simp only [Finset.sum_const, Finset.card_univ, Slot, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul]
  have hpos : 0 < A := lt_of_lt_of_le (by norm_num) ha
  calc
    _ ≤ A ^ (m * ν) * (A * A) ^ (m * ν) := by gcongr
    _ ≤ _ := by
      rw [mul_pow A A, ← pow_add, ← pow_add,
        show (10 : ℝ) * m * ν = ↑(10 * (m * ν)) by push_cast; ring,
        Real.exp_nat_mul, Real.exp_add, Real.exp_log (by positivity)]
      exact pow_le_pow_right₀ ((by norm_num : (1 : ℝ) ≤ 2).trans ha) (by omega)

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite
