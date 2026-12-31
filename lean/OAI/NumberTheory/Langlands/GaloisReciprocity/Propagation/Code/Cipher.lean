module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation.Code.Ticket

/-! The phase equation: `u + w = slope * z` (up to rounding and modular carries).
Hence in the small case `u + w` is nearly known, so reading low before or
after flip is reversible with bounded advice. In the spike case `u` is
close to slope times `z' = z − floor(w / slope)`; their readings are likewise
reversible.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation

open Real

namespace Code

variable {Y : Type} [AddCommGroup Y] {K : ℕ}

variable (b : Y) (χ : Y →+ UnitAddCircle)

def slope (K : ℕ) (b : Y) (χ : Y →+ UnitAddCircle) : ℝ :=
  K * rep (χ b)

theorem abs_slope :
    |slope K b χ| = K * ‖χ b‖ := by simp [slope, abs_mul, rep_abs]

private theorem tap_eq (v : UnitAddCircle) (r : ℝ) (hr : (r : UnitAddCircle) = v) :
    tap K v = (⌊K * r⌋ : ℤ) := by
  have h : ((rep v - r : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, rep_coe, hr, sub_self]
  obtain ⟨i, hi⟩ := (AddCircle.coe_eq_zero_iff 1).mp h
  simp at hi
  have : K * rep v = K * r + ↑((K:ℤ)*i) := by push_cast; rw [hi]; ring
  rw [tap, this, Int.floor_add_intCast]
  simp


variable [NeZero K]

private theorem equation (x : Word Y K) :
    ∃ i : ℤ,
      |x.2.2.val + (w b χ x).val - slope K b χ * x.2.1.val - i * K| ≤ 1 := by
  let r := rep (χ (y0 b x))
  let a := K * r
  let t := a + slope K b χ * x.2.1.val
  have hr : (↑(r + x.2.1.val • rep (χ b)) : UnitAddCircle) = χ x.1 := by
    unfold r y0
    rw [AddCircle.coe_add, AddCircle.coe_nsmul, rep_coe, rep_coe, map_sub, map_nsmul,
      sub_add_cancel]
  have ht : K * (r + x.2.1.val • rep (χ b)) = t := by
    unfold t a slope
    rw [nsmul_eq_mul]
    ring
  have he : ((x.2.2.val + (w b χ x).val - ⌊t⌋ + ⌊a⌋ : ℤ) : ZMod K) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← ht, ← tap_eq _ _ hr]
    change _ + (tap K (χ x.1) - x.2.2 - (⌊a⌋ : ℤ)) - _ + _ = _
    abel
  obtain ⟨i, hi⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp he
  apply_fun ((↑) : ℤ → ℝ) at hi
  push_cast at hi
  refine ⟨i, abs_le.mpr ?_⟩
  constructor <;>
    linarith [Int.floor_le t, Int.floor_le a, Int.sub_one_lt_floor t, Int.sub_one_lt_floor a]


variable {D : ℝ}

private theorem k_one : 1 ≤ (K:ℝ) := by
  exact_mod_cast NeZero.one_le

private theorem val_bounds (z : ZMod K) :
    0 ≤ (z.val:ℝ) ∧ (z.val:ℝ) ≤ K :=
  ⟨by positivity, by exact_mod_cast (ZMod.val_lt z).le⟩

private theorem carry {u v a i : ℝ} (hu : |u| ≤ K) (hv : |v| ≤ K)
    (ha : |a| ≤ D * K) (h : |u + v - a - i * K| ≤ 1) :
    |i| ≤ D + 6 := by
  have hk : 1 ≤ (K:ℝ) := k_one
  rw [abs_le] at *
  constructor <;> apply le_of_mul_le_mul_right _ (show (0:ℝ) < K by linarith) <;> linarith

private theorem first (x : Word Y K) (hc : |slope K b χ| ≤ D) :
    ∃ i : ℤ, |(i:ℝ)| ≤ D + 6 ∧
      |x.2.2.val + (w b χ x).val - slope K b χ * x.2.1.val - i * K| ≤ 1 := by
  obtain ⟨i, hi⟩ := equation b χ x
  refine ⟨i, carry ?_ ?_ ?_ hi, hi⟩
  · rw [abs_of_nonneg (val_bounds _).1]; exact (val_bounds _).2
  · rw [abs_of_nonneg (val_bounds _).1]; exact (val_bounds _).2
  · rw [abs_mul, abs_of_nonneg (val_bounds _).1]
    exact mul_le_mul hc (val_bounds x.2.1).2 (val_bounds _).1
      ((abs_nonneg _).trans hc)


theorem reversible_small (hD : 1 ≤ D) (hc : |slope K b χ| * K ≤ D) :
    Reversible D (low K b) ((low K b).comap (flip K χ)) := by
  obtain ⟨tag, ht⟩ := digit_ticket hD (fun x : Word Y K => x.2.2) (w b χ)
    (c := -1) (by simpa using inv_le_one_of_one_le₀ hD) (fun i _ => i * K)
    (by
      intro x
      obtain ⟨i, hi, hi'⟩ := first b χ x
        ((le_mul_of_one_le_right (abs_nonneg _) k_one).trans hc)
      refine ⟨i, i, hi, hi, ?_⟩
      have h : |slope K b χ * x.2.1.val| ≤ D := by
        rw [abs_mul, abs_of_nonneg (val_bounds _).1]
        exact (mul_le_mul_of_nonneg_left (val_bounds _).2 (abs_nonneg _)).trans hc
      rw [abs_le] at hi' h ⊢
      constructor <;> linarith)
  refine ⟨tag, fun x y he => ?_⟩
  rw [same_low, same_flip, ht _ _ he]


private theorem second (x : Word Y K) (hD : 1 ≤ D) (c : ℝ) (hc : D⁻¹ ≤ |c|) :
    ∃ j : ℤ, |(j:ℝ)| ≤ D + 6 ∧
      |x.2.1.val + -(↑(z' b χ c x).val:ℝ) - (w b χ x).val / c - j * K| ≤ 1 := by
  let a : ℝ := (w b χ x).val / c
  have he : ((x.2.1.val - (z' b χ c x).val - ⌊a⌋ : ℤ) : ZMod K) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    change x.2.1 - (x.2.1 - (⌊a⌋ : ℤ)) - _ = _
    abel
  obtain ⟨j,hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp he
  apply_fun ((↑) : ℤ → ℝ) at hj
  push_cast at hj
  have h : |x.2.1.val + -(↑(z' b χ c x).val:ℝ) - a - j * K| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [Int.floor_le a, Int.sub_one_lt_floor a]
  refine ⟨j, carry ?_ ?_ ?_ h, h⟩
  · rw [abs_of_nonneg (val_bounds _).1]; exact (val_bounds _).2
  · rw [abs_neg, abs_of_nonneg (val_bounds _).1]; exact (val_bounds _).2
  · unfold a
    rw [abs_div, div_eq_inv_mul, abs_of_nonneg (val_bounds _).1]
    exact mul_le_mul ((inv_anti₀ (by positivity) hc).trans (by rw [inv_inv]))
      (val_bounds _).2 (val_bounds _).1 (by positivity)


theorem reversible_spike (hD : 1 ≤ D) (hc : |slope K b χ| ≤ D)
    (hc' : D⁻¹ ≤ |slope K b χ|) :
    Reversible D (aux Y K) (new K b χ (slope K b χ)) := by
  let c := slope K b χ
  have hc0 : c ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hc')
  obtain ⟨tag, ht⟩ := digit_ticket hD (fun x : Word Y K => x.2.2) (z' b χ c) hc'
    (fun i j => i * K + c * (j * K)) (by
      intro x
      obtain ⟨i, hi, hi'⟩ := first b χ x hc
      obtain ⟨j, hj, hj'⟩ := second b χ x hD c hc'
      refine ⟨i, j, hi, hj, ?_⟩
      have mul := mul_le_mul hc hj' (abs_nonneg _) (by positivity)
      rw [← abs_mul] at mul
      rw [abs_le] at hi' mul ⊢
      constructor <;> linarith [mul_div_cancel₀ (↑(w b χ x).val:ℝ) hc0])
  refine ⟨tag, fun x y he => ?_⟩
  rw [same_aux, same_new]
  exact ht _ _ he

