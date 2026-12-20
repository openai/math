/- Changed for OAI.NumberTheory.EllipticRank: station trial signatures. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Manifest

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

namespace Params
open Classical
variable (z : Params)

theorem ok_zero : z.OK 0 := by standardize; exact integral_zero
theorem ok_one : z.OK 1 := by standardize; exact integral_one

theorem OK.add {z} {A B} (h : OK z A) (j : z.OK B) : z.OK (A+B) := by
  standardize with h j; exact h.add j

theorem OK.neg {z} {A} (h : OK z A) : z.OK (-A) := by
  standardize with h; exact h.neg

theorem OK.mul {z} {A B} (h : OK z A) (j : z.OK B) : z.OK (A*B) := by
  have l := z.finite
  standardize with l h j
  let := @Fintype.ofFinite _ l
  exact h.mul j

@[trop_trigger ht] theorem ht_add (A B) :
    z.ht (A+B) ≤ max (z.ht A) (z.ht B) + 1/(z.n:ℝˢ) := by
  have l := z.finite
  standardize with l
  rw [max_div_div_right (by positivity), ← add_div]
  exact div_le_div_of_nonneg_right (rowHt_add ..) (by positivity)

@[trop_trigger ht] theorem ht_mul (A B) :
    z.ht (A*B) ≤ z.ht A + z.ht B := by
  have l := z.finite
  standardize with l
  rw [← add_div]
  let := @Fintype.ofFinite _ l
  exact div_le_div_of_nonneg_right (rowHt_mul ..) (by positivity)

@[simp,trop_trigger ht] theorem ht_neg (A) : z.ht (-A) = z.ht A := by
  have l := z.finite; standardize with l; rw [rowHt_neg]

@[trop_trigger priceB] theorem priceB_add (A B : z.branch) :
    z.priceB (A+B) ≤ z.priceB A + z.priceB B + 1/(z.n:ℝˢ) := by
  have l := z.finite
  standardize with l
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (commonPrice_add A B) (by positivity)

@[trop_trigger priceB] theorem priceB_mul (A B : z.branch) :
    z.priceB (A*B) ≤ z.priceB A + z.priceB B := by
  have l := z.finite
  standardize with l
  rw [← add_div]
  let := @Fintype.ofFinite _ l
  exact div_le_div_of_nonneg_right (commonPrice_mul A B) (by positivity)

@[simp,trop_trigger priceB] theorem priceB_neg (A : z.branch) :
    z.priceB (-A) = z.priceB A := by
  have l := z.finite
  standardize with l
  rw [← commonPrice_neg A]; rfl

theorem vert_add (A B : z.mat) : z.vert (A+B) = (z.vert A+z.vert B) := by standardize; rfl

theorem vert_mul (A B : z.mat) : z.vert (A*B) = (z.vert A*z.vert B) := by standardize; rfl

theorem vert_neg (A : z.mat) : z.vert (-A) = (-z.vert A) := by standardize; rfl

theorem vert_one : z.vert 1 = 1 := by standardize; rfl

theorem vert_zero : z.vert 0 = 0 := by standardize; rfl

@[trop_trigger price] theorem price_add (A B) :
    z.price (A+B) ≤ z.price A + z.price B + 1/(z.n:ℝˢ) := by
  simpa only [← vert_add, priceB_vert] using z.priceB_add (z.vert A) (z.vert B)

@[trop_trigger price] theorem price_mul (A B) :
    z.price (A*B) ≤ z.price A + z.price B := by
  simpa only [← vert_mul, priceB_vert] using z.priceB_mul (z.vert A) (z.vert B)

@[simp,trop_trigger price] theorem price_neg (A) : z.price (-A) = z.price A := by
  simpa only [← vert_neg, priceB_vert] using z.priceB_neg (z.vert A)

@[simp,trop_trigger ht] theorem ht_zero : z.ht 0 = 0 := by
  have l := z.finite; standardize with l; rw [rowHt_zero, zero_div]

@[simp,trop_trigger price] theorem price_zero : z.price 0 = 0 :=
  le_antisymm ((z.price_le z.ok_zero).trans_eq z.ht_zero) (z.price_nonneg _)

@[simp,trop_trigger priceB] theorem priceB_zero : z.priceB 0 = 0 := by
  rw [← z.vert_zero, priceB_vert, price_zero]

@[simp,trop_trigger htB] theorem htB_zero : z.htB 0 = 0 := by
  rw [← z.vert_zero, htB_vert, ht_zero]

@[simp,trop_trigger ht] theorem ht_one : z.ht 1 = 0 := by
  have l := z.finite; standardize with l; rw [rowHt_one, zero_div]

@[simp,trop_trigger price] theorem price_one : z.price 1 = 0 :=
  le_antisymm ((z.price_le z.ok_one).trans_eq z.ht_one) (z.price_nonneg _)

@[simp,trop_trigger priceB] theorem priceB_one : z.priceB 1 = 0 := by
  rw [← z.vert_one, priceB_vert, price_one]

@[simp,trop_trigger htB] theorem htB_one : z.htB 1 = 0 := by
  rw [← z.vert_one, htB_vert, ht_one]

variable {z} in
theorem Cheap.add {A B} (h : z.Cheap A) (j : z.Cheap B) : z.Cheap (A+B) := by trop

variable {z} in
theorem Cheap.mul {A B} (h : z.Cheap A) (j : z.Cheap B) : z.Cheap (A*B) := by trop

variable {z} in
theorem Cheap.neg {A} (h : z.Cheap A) : z.Cheap (-A) := by trop

variable {z} in
theorem CheapB.add {A B} (h : z.CheapB A) (j : z.CheapB B) : z.CheapB (A+B) := by trop

variable {z} in
theorem CheapB.mul {A B} (h : z.CheapB A) (j : z.CheapB B) : z.CheapB (A*B) := by trop

variable {z} in
theorem CheapB.neg {A} (h : z.CheapB A) : z.CheapB (-A) := by trop

variable {z}

theorem Pass.neg {x y A} (h : z.Pass x y A) : z.Pass x y (-A) :=
  ⟨h.left, h.right, h.ok.neg, by rw [ht_neg]; exact h.covers⟩

theorem Pass.add {x y A B} (h : z.Pass x y A) (j : z.Pass x y B) : z.Pass x y (A+B) :=
  ⟨h.left, h.right, h.ok.add j.ok, by trop [h.covers, j.covers]⟩

theorem Pass.mul {x y w A B} (h : z.Pass y w A) (j : z.Pass x y B) : z.Pass x w (A*B) :=
  ⟨j.left, h.right, h.ok.mul j.ok, by trop [h.covers, j.covers]⟩

theorem Width.pass {x y} (h : z.Width x) (j : z.Width y) (he : x ≤ₐ[z.sharp.v] y) :
    z.Pass x y 1 :=
  ⟨h, j, z.ok_one, by trop⟩

theorem Width.diag {x} (h : z.Width x) : z.Pass x x 1 :=
  h.pass h (by trop)

variable (z)

theorem ok_scalar {x} (hx : NF.Whole x) : z.OK (z.scalar x) := by
  standardize with hx; exact integral_one.smul hx

theorem ht_scalar (x) : z.ht (z.scalar x) ≤ NF.home x / z.n := by
  have l := z.finite
  standardize with l
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (rowHt_smul ..).trans (by rw [rowHt_one, add_zero])

theorem price_scalar {x} (hx : NF.Whole x) :
    z.price (z.scalar x) ≤ NF.home x / z.n :=
  (z.price_le (z.ok_scalar hx)).trans (z.ht_scalar x)

theorem price_scalar_inv {x} (hx : NF.Whole x) (h : x ≠ 0) :
    z.price (z.scalar x⁻¹) ≤ NF.home x / z.n := by
  have l := z.finite
  standardize with l hx h
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Clear.rowPrice_le ⟨h, hx, ?_, le_rfl, ?_⟩
  · rw [smul_smul, mul_inv_cancel₀ h, one_smul]; exact integral_one
  · rw [smul_smul, mul_inv_cancel₀ h, one_smul, rowHt_one]
    exact house_nonneg _

@[internal] def natMat (n : ℕˢ) := z.scalar (z.k.nn n)

theorem ok_natMat (n) : z.OK (z.natMat n) := by
  apply ok_scalar; standardize; exact isIntegral_natCast _

@[internal,trop_unfold] def logSize (n : ℕˢ) : ℝˢ := hlog n / z.n

theorem home_nn (n) : NF.home (z.k.nn n) / z.n ≤ z.logSize n := by
  standardize
  apply div_le_div_of_nonneg_right _ (by positivity)
  rcases Nat.eq_zero_or_pos n with h|h
  · simp [h, house_zero]
  rw [house_le]
  have h₁ : 1 ≤ (n : ℝ) := by exact_mod_cast h
  exact ⟨Real.log_nonneg h₁, fun σ => by rw [Real.exp_log (by positivity), map_natCast,
    Complex.norm_natCast]⟩

@[trop_trigger ht] theorem ht_natMat (n) : z.ht (z.natMat n) ≤ z.logSize n :=
  (z.ht_scalar _).trans (z.home_nn n)

@[trop_trigger price] theorem price_natMat (n) : z.price (z.natMat n) ≤ z.logSize n :=
  (z.price_le (z.ok_natMat n)).trans (z.ht_natMat n)

theorem powMat_ofNat (p) (e : ℕˢ) : z.powMat p e = z.natMat (p.nat ^ e) := by
  standardize; simp

theorem ok_powMat (p) (e : ℕˢ) : z.OK (z.powMat p e) := by
  rw [powMat_ofNat]; exact z.ok_natMat _

theorem logSize_power (p : HPrime) (e : ℕˢ) :
    z.logSize (p.nat ^ e) = z.fare p e := by
  standardize; rw [Nat.cast_pow, Real.log_pow, Int.cast_natCast]

@[trop_trigger ht] theorem ht_powMat (p) (e : ℕˢ) :
    z.ht (z.powMat p e) ≤ z.fare p e := by
  rw [powMat_ofNat, ← logSize_power]
  exact z.ht_natMat _

theorem fare_add (p e e') : z.fare p (e+e') = z.fare p e + z.fare p e' := by
  standardize; simp [add_mul, add_div]

theorem powMat_add (p e e') : z.powMat p (e+e') = z.powMat p e * z.powMat p e' := by
  have l := z.finite
  standardize with l
  let := @Fintype.ofFinite _ l
  rw [zpow_add₀ (by exact_mod_cast p.2.ne_zero), smul_mul_assoc, one_mul, smul_smul]

@[simp] theorem powMat_zero (p) : z.powMat p 0 = 1 := by standardize; simp

@[trop_trigger price] theorem price_powMat (p e) :
    z.price (z.powMat p e) ≤ |z.fare p e| := by
  have d : (∃ i : ℕˢ, e = i) ∨ (∃ i : ℕˢ, e = -(i:ℤˢ)) := by
    standardize
    cases e with
    | ofNat i => exact .inl ⟨i,rfl⟩
    | negSucc i => exact .inr ⟨i+1,rfl⟩
  rcases d with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · exact (z.price_le (z.ok_powMat p i)).trans ((z.ht_powMat p i).trans (le_abs_self _))
  · rw [show z.fare p (-i) = -z.fare p i by standardize; simp [neg_div], abs_neg,
        show z.powMat p (-i) = z.scalar (z.k.nn (p.nat ^ i))⁻¹ by standardize; simp]
    refine (z.price_scalar_inv ?_ ?_).trans ((z.home_nn _).trans ?_)
    · standardize; exact isIntegral_natCast _
    · standardize; exact_mod_cast pow_ne_zero i p.2.ne_zero
    · rw [logSize_power]; exact le_abs_self _

end Params
end OAI.NumberTheory.RankCircuits.Square
