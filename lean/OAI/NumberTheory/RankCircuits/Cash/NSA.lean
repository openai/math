module

public import OAI.NumberTheory.RankCircuits.Cash
public import OAI.NumberTheory.RankCircuits.NSA.Real

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Cash.NSARules

open OAI.NumberTheory.RankCircuits.NSA

instance : Embedding ℕˢ ℝˢ where
  order := inferInstance
  send := hnatCast
  mono := hnatCast_strictMono
  discrete := true
  gap _ x y h := by
    simpa [hnatCast_add] using (hnatCast_le (α := ℝ)).mpr (hnat_lt.mp h)

instance : Embedding ℤˢ ℝˢ where
  order := inferInstance
  send := hintCast
  mono := hintCast_strictMono
  discrete := true
  gap _ x y h := by
    simpa [hintCast_add] using (hintCast_le (α := ℝ)).mpr (hint_lt.mp h)

instance : Preferred ℕˢ := ⟨ℝˢ⟩
instance : Preferred ℤˢ := ⟨ℝˢ⟩

instance : Embedding ℝ ℝˢ where
  order := inferInstance
  send := std
  mono := std_strictMono

@[cash_rule] theorem nat_natCast (n : ℕ) :
    (hnatCast (n : ℕˢ) : ℝˢ) = n := hnatCast_natCast n

@[cash_rule] theorem nat_num (n : ℕ) [n.AtLeastTwo] :
    (hnatCast (ofNat(n) : ℕˢ) : ℝˢ) = ofNat(n) := hnatCast_ofNat n

@[cash_rule] theorem nat_one :
    (hnatCast (1 : ℕˢ) : ℝˢ) = 1 := hnatCast_one

@[cash_rule] theorem nat_zero :
    (hnatCast (0 : ℕˢ) : ℝˢ) = 0 := hnatCast_zero

@[cash_rule] theorem nat_add (x y : ℕˢ) :
    (hnatCast (x + y) : ℝˢ) = hnatCast x + hnatCast y := hnatCast_add x y

@[cash_rule] theorem nat_mul (x y : ℕˢ) :
    (hnatCast (x * y) : ℝˢ) = hnatCast x * hnatCast y := hnatCast_mul x y

@[cash_rule] theorem nat_pow (x : ℕˢ) (n : ℕ) :
    (hnatCast (x ^ n) : ℝˢ) = hnatCast x ^ n := hnatCast_pow x n

@[cash_rule] theorem nat_max (x y : ℕˢ) :
    (hnatCast (max x y) : ℝˢ) = max (hnatCast x) (hnatCast y) :=
  by standardize; exact Nat.cast_max ..

@[cash_rule] theorem nat_min (x y : ℕˢ) :
    (hnatCast (min x y) : ℝˢ) = min (hnatCast x) (hnatCast y) :=
  by standardize; exact Nat.cast_min ..

@[cash_rule] theorem nat_hpow (x : ℕˢ) (n : ℕˢ) :
    (hnatCast (x ^ n) : ℝˢ) = hnatCast x ^ n := hnatCast_hpow x n

@[cash_rule] theorem int_natCast (n : ℕ) :
    (hintCast (n : ℤˢ) : ℝˢ) = n := hintCast_natCast n

@[cash_rule] theorem int_num (n : ℕ) [n.AtLeastTwo] :
    (hintCast (ofNat(n) : ℤˢ) : ℝˢ) = ofNat(n) := hintCast_ofNat n

@[cash_rule] theorem int_one :
    (hintCast (1 : ℤˢ) : ℝˢ) = 1 := hintCast_one

@[cash_rule] theorem int_zero :
    (hintCast (0 : ℤˢ) : ℝˢ) = 0 := hintCast_zero

@[cash_rule] theorem int_add (x y : ℤˢ) :
    (hintCast (x + y) : ℝˢ) = hintCast x + hintCast y := hintCast_add x y

@[cash_rule] theorem int_mul (x y : ℤˢ) :
    (hintCast (x * y) : ℝˢ) = hintCast x * hintCast y := hintCast_mul x y

@[cash_rule] theorem int_pow (x : ℤˢ) (n : ℕ) :
    (hintCast (x ^ n) : ℝˢ) = hintCast x ^ n := hintCast_pow x n

@[cash_rule] theorem int_max (x y : ℤˢ) :
    (hintCast (max x y) : ℝˢ) = max (hintCast x) (hintCast y) := by standardize; exact Int.cast_max

@[cash_rule] theorem int_min (x y : ℤˢ) :
    (hintCast (min x y) : ℝˢ) = min (hintCast x) (hintCast y) := by standardize; exact Int.cast_min

@[cash_rule] theorem int_sub (x y : ℤˢ) :
    (hintCast (x - y) : ℝˢ) = hintCast x - hintCast y := hintCast_sub x y

@[cash_rule] theorem int_neg (x : ℤˢ) :
    (hintCast (-x) : ℝˢ) = -hintCast x := hintCast_neg x

@[cash_rule] theorem int_abs (x : ℤˢ) :
    (hintCast |x| : ℝˢ) = |hintCast x| := by standardize; exact Int.cast_abs

@[cash_rule] theorem int_intCast (n : ℤ) :
    (hintCast (n : ℤˢ) : ℝˢ) = n := hintCast_intCast n

@[cash_rule] theorem int_hpow (x : ℤˢ) (n : ℕˢ) :
    (hintCast (x ^ n) : ℝˢ) = hintCast x ^ n := hintCast_hpow x n

@[cash_rule] theorem real_natCast (n : ℕ) :
    (std (n : ℝ) : ℝˢ) = n := rfl

@[cash_rule] theorem real_num (n : ℕ) [n.AtLeastTwo] :
    (std (ofNat(n) : ℝ) : ℝˢ) = ofNat(n) := rfl

@[cash_rule] theorem real_one :
    (std (1 : ℝ) : ℝˢ) = 1 := rfl

@[cash_rule] theorem real_zero :
    (std (0 : ℝ) : ℝˢ) = 0 := rfl

@[cash_rule] theorem real_add (x y : ℝ) :
    (std (x + y) : ℝˢ) = std x + std y := std_add x y

@[cash_rule] theorem real_mul (x y : ℝ) :
    (std (x * y) : ℝˢ) = std x * std y := std_mul x y

@[cash_rule] theorem real_pow (x : ℝ) (n : ℕ) :
    (std (x ^ n) : ℝˢ) = std x ^ n := std_pow x n

@[cash_rule] theorem real_max (x y : ℝ) :
    (std (max x y) : ℝˢ) = max (std x) (std y) := by standardize; rfl

@[cash_rule] theorem real_min (x y : ℝ) :
    (std (min x y) : ℝˢ) = min (std x) (std y) := by standardize; rfl

@[cash_rule] theorem real_sub (x y : ℝ) :
    (std (x - y) : ℝˢ) = std x - std y := std_sub x y

@[cash_rule] theorem real_neg (x : ℝ) :
    (std (-x) : ℝˢ) = -std x := std_neg x

@[cash_rule] theorem real_abs (x : ℝ) :
    (std |x| : ℝˢ) = |std x| := std_abs x

@[cash_rule] theorem real_intCast (n : ℤ) :
    (std (n : ℝ) : ℝˢ) = n := rfl

local instance : Proof.Setup ℝ := ⟨inferInstance, inferInstance, inferInstance⟩
@[cash_rule] theorem nat_sub (x y : ℕˢ) :
    ((x-y : ℕˢ) : ℝˢ) = max ((x : ℝˢ) - y) 0 := by
  standardize
  exact Rules.castNatSub (K := ℝ) x y

@[cash_rule rhs] theorem nat_nonneg (x : ℕˢ) :
    0 ≤ (x : ℝˢ) := by standardize; exact Nat.cast_nonneg _

@[cash_rule lhs] theorem nat_div (x y : ℕˢ) :
    ((x/y : ℕˢ) : ℝˢ) ≤ x ∧
    x / y * y ≤ x ∧
    (y = 0 ∨ x < (x/y+1)*y) ∧
    (x/y = 0 ∨ y > 0) := by
  standardize
  exact Rules.castNatDiv (K := ℝ) x y

@[cash_rule] theorem nat_mod (x y : ℕˢ) :
    ((x % y : ℕˢ) : ℝˢ) = x - y*↑(x/y) := by
  standardize
  exact Rules.castNatMod (K := ℝ) x y

@[cash_rule] theorem int_nat (x : ℕˢ) :
    ((x : ℤˢ) : ℝˢ) = x :=
  hintCast_hnatCast x

@[cash_rule] theorem nat_std (x : ℕ) :
    ((std x : ℕˢ) : ℝˢ) = x :=
  hnatCast_std x

@[cash_rule] theorem int_std (x : ℤ) :
    ((std x : ℤˢ) : ℝˢ) = x :=
  hintCast_std x

@[cash_rule] theorem real_div (x y : ℝ) :
    std (x / y) = std x / std y := std_div x y

@[cash_rule] theorem real_inv (x : ℝ) :
    std (x⁻¹) = (std x)⁻¹ := std_inv x

@[cash_rule] theorem real_zpow (x : ℝ) (z : ℤ) :
    std (x ^ z) = std x ^ z := std_zpow x z

@[cash_rule] theorem real_hnorm (x : ℝ) :
    std ‖x‖ = |std x| := real_abs x

@[cash_rule] theorem real_hdist (x y : ℝ) :
    std (dist x y) = |std x - std y| := by rw [Rules.realDist, real_abs, real_sub]

@[cash_rule] theorem real_sqrt (x : ℝ) :
    std (√x) = hsqrt (std x) := by standardize; rfl

@[cash_rule rhs] theorem hyper_sqrt (x : ℝˢ) :
    0 ≤ hsqrt x ∧
    x ≤ hsqrt x^2 ∧
    (x < 0 ∨ hsqrt x^2 = x) ∧
    (hsqrt x = 0 ∨ 0 < x) ∧
    (x ≤ 0 ∨ 0 < hsqrt x) :=
  by standardize; exact Rules.realSqrt x

@[cash_rule lhs] theorem hyper_floor (x : ℝˢ) :
    (hfloor x : ℝˢ) ≤ x ∧ x < (hfloor x : ℝˢ) + 1 :=
  by standardize; exact Rules.realFloor x

@[cash_rule rhs] theorem hyper_ceil (x : ℝˢ) :
    x ≤ (hceil x : ℝˢ) ∧ (hceil x : ℝˢ) < x + 1 :=
  by standardize; exact Rules.realCeil x

@[cash_rule] theorem hyper_nfloor (x : ℝˢ) :
    (hnfloor x : ℝˢ) = max (hfloor x : ℝˢ) 0 :=
  by standardize; rw [Rules.realNFloor]; exact Rules.castIntToNat (K := ℝ) _

@[cash_rule] theorem hyper_nceil (x : ℝˢ) :
    (hnceil x : ℝˢ) = max (hceil x : ℝˢ) 0 :=
  by standardize; rw [Rules.realNCeil]; exact Rules.castIntToNat (K := ℝ) _

@[cash_rule] theorem hyper_powAdd (x : ℝˢ) (m n : ℕˢ) :
    x ^ (m+n) = x^m * x^n := by standardize; exact pow_add _ _ _

@[cash_rule] theorem hyper_powCast (x : ℝˢ) (n : ℕ) :
    x ^ (n : ℕˢ) = x ^ n := by standardize; rfl

@[cash_rule] theorem hyper_powStd (x : ℝˢ) (n : ℕ) :
    x ^ (std n) = x ^ n := by standardize; rfl

@[cash_rule] theorem hyper_powNum (x : ℝˢ) (n : ℕ) [n.AtLeastTwo] :
    x ^ (ofNat(n) : ℕˢ) = x ^ n := hyper_powCast x n

@[cash_rule] theorem hyper_powZero (x : ℝˢ) :
    x ^ (0 : ℕˢ) = 1 := by standardize; exact pow_zero _

@[cash_rule] theorem hyper_powOne (x : ℝˢ) :
    x ^ (1 : ℕˢ) = x := by standardize; exact pow_one _

@[cash_rule rhs] theorem hyper_powFacts (x : ℝˢ) (n : ℕˢ) :
    (0 ≤ x^n ∨ x < 0) ∧
    (0 < x^n ∨ x ≤ 0) ∧
    (1 ≤ x^n ∨ x < 1) := by
  standardize
  exact Rules.powFacts (K := ℝ) x n
