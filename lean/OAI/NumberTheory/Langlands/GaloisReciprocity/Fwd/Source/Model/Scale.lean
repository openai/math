module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source.Interpolation
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source.Budget

/-!
# Arithmetic amplitude
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source

open Filter
open scoped Topology ComplexConjugate
open Real

variable {ℓ : ℕ} [Fact ℓ.Prime]

namespace Model

variable (m : Model ℓ)

def bias : Ori → ℝ
  | .low => log (m.n : ℝ)
  | .high => 0

def slope (b : Ori) : ℝ := ((m.w : ℝ) / 2) * (sign b : ℝ)

def target (b : Ori) (x : ℝ) := m.bias b + m.slope b * x

lemma slope_abs (b) : |m.slope b| ≤ m.w := by
  cases b <;> simp [slope, sign, abs_div]

structure Scale where
  amp : Ori → ℝ → m.E
  lamp : Ori → ℝ → ℝ

instance : Inhabited m.Scale := ⟨⟨0, 0⟩⟩

namespace Scale

variable {m} (s : m.Scale)

def fac (b : Ori) (x y : ℝ) := exp (s.lamp b y + m.target b x)

structure Good (M : ℕ) (ε : ℝ) : Prop where
  alpha (b y) : m.α (s.amp b y) = exp (s.lamp b y)
  fit (b y) : |s.lamp b y + m.target b y| ≤ ε
  cost (b y) (hy : |y| ≤ (M : ℝ) ^ 79 + 1) :
    m.Stamp M 1 1 (s.amp b y) ∧ m.Stamp M 1 1 (s.amp b y)⁻¹

lemma Good.error {s : m.Scale} {M ε} (h : s.Good M ε) (b x y) :
    |s.fac b x y - 1| ≤ exp (ε + m.w * |y - x|) - 1 := by
  let a := s.lamp b y + m.target b x
  have bound : |a| ≤ ε + m.w * |y - x| := calc
    _ = |(s.lamp b y + m.target b y) - m.slope b * (y - x)| := by
      congr 1
      unfold a target
      ring
    _ ≤ _ := by
      refine (abs_sub ..).trans ?_
      rw [abs_mul]
      exact add_le_add (h.fit b y)
        (mul_le_mul_of_nonneg_right (m.slope_abs b) (abs_nonneg _))
  change |exp a - 1| ≤ _
  refine abs_le.mpr ⟨?_, by linarith [exp_le_exp.mpr ((le_abs_self a).trans bound)]⟩
  have ha := add_one_le_exp a
  have he := add_one_le_exp (ε + m.w * |y - x|)
  linarith [neg_le_abs a]

end Scale

lemma tiny_base (ε : ℝ) (he : 0 < ε) :
    ∃ (t : ℝ) (x : m.E) (d : ℕ) (H : ℝ), 0 < t ∧ t ≤ ε ∧ ℓ.Coprime d ∧ 0 ≤ H ∧
      m.α x = exp t ∧ Small d H x ∧ Small d H x⁻¹ := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((ℓ : ℝ) / ε)
  let a := ℓ * k + 1
  let b := ℓ * (k + 1) + 1
  have b_eq : b = a + ℓ := by dsimp [a, b]; ring
  have ap : 0 < a := Nat.succ_pos _
  have bp : 0 < b := Nat.succ_pos _
  have lp := (Fact.out : ℓ.Prime).pos
  let q : ℝ := (b : ℝ) / a
  have lt : 1 < q := by
    apply (one_lt_div (by positivity)).mpr
    exact_mod_cast show a < b by omega
  have ak : k ≤ a := (Nat.le_mul_of_pos_left _ lp).trans (Nat.le_succ _)
  refine ⟨log q, (b : m.E) / a, a * b, (b : ℝ), log_pos lt, ?_,
    (show ℓ.Coprime a by simp [a]).mul_right (by simp [b]), by positivity, ?_, ?_, ?_⟩
  · refine (log_le_sub_one_of_pos (by linarith : 0 < q)).trans ?_
    apply (sub_le_iff_le_add).mpr
    apply (div_le_iff₀ (by positivity)).mpr
    rw [b_eq, Nat.cast_add]
    linarith [(div_le_iff₀ he).mp (hk.le.trans (show (k : ℝ) ≤ a by exact_mod_cast ak))]
  · rw [exp_log (by linarith : 0 < q)]
    simp [q]
  · rw [div_eq_mul_inv]
    exact ((Small.natCast _).mul (Small.inv_natCast a ap)).mono (by simp) (by simp)
  · rw [inv_div, div_eq_mul_inv]
    exact ((Small.natCast _).mul (Small.inv_natCast b bp)).mono (by simp)
      (by rw [mul_one]; exact_mod_cast (show a ≤ b by omega))

-- Round amplitudes using a fixed base for this tolerance.
-- Both signs of powers are affordable.
lemma scale {ε} (he : 0 < ε) : ∀ᶠ M in atTop, ∃ s : m.Scale, s.Good M ε := by
  obtain ⟨t, x, d, H, ht, te, cop, hH, α, h, g⟩ := m.tiny_base ε he
  let B := |log (m.n : ℝ)| + 2 * m.w
  let k (b : Ori) (y : ℝ) := ⌊-m.target b y / t⌋
  have fit (b y) : |k b y * t + m.target b y| ≤ t := by
    have le : (k b y : ℝ) * t ≤ -m.target b y := (le_div_iff₀ ht).mp (Int.floor_le _)
    have gt : -m.target b y < ((k b y : ℝ) + 1) * t :=
      (div_lt_iff₀ ht).mp (Int.lt_floor_add_one _)
    exact abs_le.mpr (by constructor <;> linarith)
  filter_upwards [absorb_signed x d cop ((B + t) / t) H hH h g, eventually_ge_atTop 1]
    with M pow hm
  refine ⟨⟨fun b y ↦ x ^ k b y, fun b y ↦ k b y * t⟩,
    fun b y ↦ ?_, fun b y ↦ (fit b y).trans te, fun b y hy ↦ ?_⟩
  · change m.α (x ^ k b y) = ((exp (k b y * t) : ℝ) : ℂ)
    rw [map_zpow₀, α]
    push_cast
    rw [Complex.exp_int_mul]
  · have lb : 1 ≤ (M : ℝ) ^ 79 := one_le_pow₀ (by exact_mod_cast hm)
    have cost : |m.target b y| ≤ B * (M : ℝ) ^ 79 := by
      refine (abs_add_le ..).trans ?_
      rw [abs_mul]
      have bo : |m.bias b| ≤ |log (m.n : ℝ)| := by cases b <;> simp [bias]
      calc
        _ ≤ |log (m.n : ℝ)| * (M : ℝ) ^ 79 + m.w * (2 * (M : ℝ) ^ 79) := by
          apply add_le_add
          · exact bo.trans (le_mul_of_one_le_right (by positivity) lb)
          · exact mul_le_mul (m.slope_abs b) (by linarith) (abs_nonneg _) (by positivity)
        _ = _ := by dsimp [B]; ring
    have le : |(k b y : ℝ)| ≤ (B + t) / t * (M : ℝ) ^ 79 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ht]
      rw [← abs_of_pos ht, ← abs_mul, abs_of_pos ht]
      have := fit b y
      exact (abs_le.mpr (by constructor <;> linarith [abs_le.mp cost, abs_le.mp this,
        mul_le_mul_of_nonneg_left lb ht.le]))
    refine ⟨stamp_of (pow _ le), stamp_of ?_⟩
    simpa using pow (-k b y) (by simpa)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source.Model
