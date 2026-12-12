module

public import OAI.NumberTheory.Transcendence.Torsion.Tate

/-!
# Kummer displacement on exponential fibers

For an automorphism σ of ℂ over ℚ and logarithms satisfying σ(exp x) = exp y,
`shiftHat` measures the displacement of the compatible roots exp(x/n) under
σ relative to exp(y/n). The point exp x need not be algebraic.
The 2-adic component `shift` satisfies the cocycle identity with respect
to the cyclotomic character `χ`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Kummer

open scoped Real
open Complex

variable (σ : Gal(ℂ/ℚ))

/-- Adelic cyclotomic character via restriction to qbar. -/
def χHat : Gal(ℂ/ℚ) →* ZHatˣ := cycHat.comp galRes

lemma χHat_spec (n : ℕ) [NeZero n] (u : ZMod n) :
    σ (tateChar n u) = tateChar n (ZHat.mod n (χHat σ) * u) := by
  unfold χHat
  rw [← coe_galRes, MonoidHom.comp_apply, mod_cycHat, gal_tateChar]

private lemma exp_div_pow {m n : ℕ} [NeZero n] (d : m ∣ n) (x : ℂ) :
    exp (x / n) ^ (n / m) = exp (x / m) := by
  have hn := NeZero.ne n
  have hm : m ≠ 0 := ne_zero_of_dvd_ne_zero hn d
  rw [← exp_nat_mul, Nat.cast_div d (by exact_mod_cast hm)]
  congr 1
  field_simp

private lemma exists_mod {x y : ℂ} (h : σ (exp x) = exp y) (n : ℕ) [NeZero n] :
    ∃ u : ZMod n, σ (exp (x / n)) = exp (y / n) * tateChar n u := by
  let z := σ (exp (x / n)) / exp (y / n)
  have hz : z ^ n = 1 := by
    unfold z
    have hem (x : ℂ) : exp (x / n) ^ n = exp x := by
      simpa using exp_div_pow (one_dvd n) x
    rw [div_pow, ← map_pow, hem, hem, h, div_self (exp_ne_zero _)]
  let a : qbar := ⟨z, by
    change IsIntegral ℚ _
    exact IsIntegral.of_pow (NeZero.pos n) (by rw [hz]; exact isIntegral_one)⟩
  obtain ⟨u, hu⟩ := exists_tateChar (z := a) (Subtype.ext hz)
  exact ⟨u, by rw [hu]; change _ = _ * (_ / _); field_simp⟩

lemma exists_shiftHat (x y : ℂ) :
    ∃ u : ZHat, σ (exp x) = exp y → ∀ (n : ℕ) [NeZero n],
      σ (exp (x / n)) = exp (y / n) * tateChar n (ZHat.mod n u) := by
  by_cases h : σ (exp x) = exp y
  · choose a ha using fun n : ℕ+ => exists_mod σ h n
    have ha' (m n : ℕ+) (d : (m : ℕ) ∣ n) : (a n).cast = a m := by
      have hm := ha m
      rw [← exp_div_pow d _, map_pow, ha n, mul_pow, exp_div_pow d] at hm
      apply injective_tateChar
      rw [← tateChar_pow_div d]
      exact Subtype.ext (mul_left_cancel₀ (exp_ne_zero _) hm)
    refine ⟨ZHat.lift a ha', fun _ n _ => ?_⟩
    rw [show ZHat.mod n (ZHat.lift a ha') = a ⟨n, NeZero.pos n⟩ from
      ZHat.mod_lift _ ha' ⟨_, _⟩]
    exact ha ⟨_, _⟩
  · exact ⟨0, fun hh => (h hh).elim⟩

/-- Adelic Kummer displacement. Requires σ(eˣ) = eʸ; otherwise unspecified. -/
def shiftHat (x y : ℂ) : ZHat := (exists_shiftHat σ x y).choose

variable {σ}

lemma shiftHat_spec {x y : ℂ} (h : σ (exp x) = exp y) (n : ℕ) [NeZero n] :
    σ (exp (x / n)) = exp (y / n) * tateChar n (ZHat.mod n (shiftHat σ x y)) :=
  (exists_shiftHat ..).choose_spec h n

def two : Nat.Primes := ⟨2, Nat.prime_two⟩

/-- 2-adic cyclotomic character. -/
def χ : Gal(ℂ/ℚ) →* ℤ_[2]ˣ :=
  (Units.map (ZHat.proj two).toMonoidHom).comp χHat

/-- 2-adic Kummer displacement. Requires σ(eˣ) = eʸ; otherwise unspecified. -/
def shift (σ : Gal(ℂ/ℚ)) (x y : ℂ) : ℤ_[2] :=
  ZHat.proj two (shiftHat σ x y)

lemma χ_spec (σ : Gal(ℂ/ℚ)) (n : ℕ) (u : ZMod (2^n)) :
    σ (tateChar (2^n) u) = tateChar (2^n) (PadicInt.toZModPow n (χ σ) * u) := by
  rw [χHat_spec]
  congr 3
  exact ZHat.mod_prime_pow two n _

lemma shift_spec {x y : ℂ} (h : σ (exp x) = exp y) (n : ℕ) :
    σ (exp (x / 2^n)) =
      exp (y / 2^n) * tateChar (2^n) (PadicInt.toZModPow n (shift σ x y)) := by
  have hh := shiftHat_spec h (2^n)
  push_cast at hh
  rw [hh]
  congr 3
  exact ZHat.mod_prime_pow two n _

lemma toZModPow_shift {x y : ℂ} (h : σ (exp x) = exp y) {n : ℕ} {a : ZMod (2^n)}
    (ha : σ (exp (x / 2^n)) = exp (y / 2^n) * tateChar (2^n) a) :
    PadicInt.toZModPow n (shift σ x y) = a := by
  rw [shift_spec h] at ha
  exact injective_tateChar _ (Subtype.ext (mul_left_cancel₀ (exp_ne_zero _) ha))

lemma shift_eq {x y : ℂ} (h : σ (exp x) = exp y) {a : ℤ_[2]}
    (ha : ∀ n : ℕ, σ (exp (x / 2^n)) =
      exp (y / 2^n) * tateChar (2^n) (PadicInt.toZModPow n a)) : shift σ x y = a :=
  PadicInt.ext_of_toZModPow.mp fun n => toZModPow_shift h (ha n)

@[simp]
lemma shift_one (x : ℂ) : shift 1 x x = 0 :=
  shift_eq rfl (by simp)

lemma shift_comp {τ : Gal(ℂ/ℚ)} {x y z : ℂ} (h : σ (exp x) = exp y)
    (i : τ (exp y) = exp z) :
    shift (τ * σ) x z = shift τ y z + (χ τ).val * shift σ x y := by
  apply shift_eq (show τ (σ (exp x)) = exp z by rw [h, i])
  intro n
  change τ (σ _) = _
  rw [shift_spec h, map_mul, shift_spec i, χ_spec, mul_assoc, map_add,
    map_mul (PadicInt.toZModPow n), AddChar.map_add_eq_mul]
  rfl

lemma shift_add {x y x' y' : ℂ} (h : σ (exp x) = exp y)
    (h' : σ (exp x') = exp y') :
    shift σ (x + x') (y + y') = shift σ x y + shift σ x' y' := by
  apply shift_eq (by rw [exp_add, map_mul, h, h', exp_add])
  intro n
  rw [add_div, exp_add, map_mul, shift_spec h, shift_spec h', mul_mul_mul_comm, ← exp_add,
    ← add_div, map_add, AddChar.map_add_eq_mul]
  rfl

@[simp]
lemma shift_zero (σ : Gal(ℂ/ℚ)) : shift σ 0 0 = 0 :=
  shift_eq (by simp) (by simp)

lemma shift_neg {x y : ℂ} (h : σ (exp x) = exp y) :
    shift σ (-x) (-y) = -shift σ x y := by
  rw [eq_neg_iff_add_eq_zero, ← shift_add (by rw [exp_neg, map_inv₀, h, exp_neg]) h]
  simp

lemma shift_zsmul {x y : ℂ} (h : σ (exp x) = exp y) (n : ℤ) :
    shift σ (n • x) (n • y) = n • shift σ x y := by
  have hc (m : ℤ) : σ (exp (m • x)) = exp (m • y) := by
    rw [zsmul_eq_mul, zsmul_eq_mul, exp_int_mul, exp_int_mul, map_zpow₀, h]
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_smul, add_smul, add_smul, one_smul, one_smul, one_smul,
      shift_add (hc _) h, ih]
  | pred n ih =>
    rw [sub_smul, sub_smul, sub_smul, one_smul, one_smul, one_smul]
    simp only [sub_eq_add_neg]
    rw [shift_add (hc _) (by rw [exp_neg, map_inv₀, h, exp_neg]), shift_neg h, ih]

lemma shift_sum {ι : Type*} (s : Finset ι) {x y : ι → ℂ}
    (h : ∀ i, σ (exp (x i)) = exp (y i)) :
    shift σ (∑ i ∈ s, x i) (∑ i ∈ s, y i) = ∑ i ∈ s, shift σ (x i) (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, Finset.sum_insert has,
      shift_add (h _) (by simp [exp_sum, h]), ih]

@[simp]
lemma shift_theta_zero (σ : Gal(ℂ/ℚ)) :
    shift σ (2 * π * I) 0 = (χ σ).val := by
  apply shift_eq (by simp)
  intro n
  have := χ_spec σ n 1
  rw [tateChar_one, mul_one, coe_tateRoot] at this
  simpa using this

@[simp]
lemma shift_zero_theta (σ : Gal(ℂ/ℚ)) :
    shift σ 0 (2 * π * I) = -1 := by
  apply shift_eq (by simp)
  intro n
  rw [map_neg, map_one, show (-1 : ZMod (2^n)) = ((-1 : ℤ) : _) by simp,
    coe_tateChar_intCast, ← exp_add]
  simp [neg_div]

@[simp]
lemma shift_theta (σ : Gal(ℂ/ℚ)) :
    shift σ (2 * π * I) (2 * π * I) = (χ σ).val - 1 := by
  simpa [sub_eq_add_neg] using shift_add (σ := σ) (x := 2 * π * I) (y := 0)
    (x' := 0) (y' := 2 * π * I) (by simp) (by simp)

end OAI.NumberTheory.Transcendence.Schanuel.Kummer
