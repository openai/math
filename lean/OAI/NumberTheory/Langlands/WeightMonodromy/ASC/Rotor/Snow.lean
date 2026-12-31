module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Blows

/-!
# Coarse low winding estimates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

def loadFactor (c : ℝ) := 10 + 10 * c

def snow (b : Plate) (c B τ κ : ℝ) : ℝ :=
  loadFactor c * (B/κ)^2 * b.a * (b.U * b.a + τ)

def lowFactor (c : ℝ) := loadFactor c * (7 + 100 * Real.pi)

variable {b : Plate} (ok : b.OK)
  {c B τ κ : ℝ} (hc : 0 < c) (hB : 1 ≤ B) (hτ : 0 < τ)
  (hk : 0 < κ) (hl : κ ≤ 1)

theorem snowLog {l : ℝ} (hp : 0 < l) :
    l * Real.log (2/l) ≤ 2 := by
  have : 0 < 2/l := by positivity
  calc
    _ ≤ l * (2/l) := mul_le_mul_of_nonneg_left (Real.log_le_self this.le) hp.le
    _ = _ := mul_div_cancel₀ _ hp.ne'

include hc

theorem snowHeight {l : ℝ} (hp : 0 < l) :
    b.a * (2*b.U*b.a) + c*b.U*b.a^2*l*Real.log (2/l) ≤ loadFactor c * b.U*b.a^2 := by
  have U : 0 < b.U := Real.exp_pos _
  calc
    _ = (2 + c * (l * Real.log (2/l))) * b.U*b.a^2 := by ring
    _ ≤ _ := by
      gcongr
      unfold loadFactor
      nlinarith [snowLog hp]

include ok hB hτ hk hl

/-- The sum of winding estimate and fresh-place expense. -/
theorem snowDrift {s l : ℝ} (hs : 1 ≤ s) (le : s ≤ B)
    (hp : 0 < l) (lt : l ≤ 1) :
    s * (c * b.U * b.a^2 * l * ((1+κ/s)*Real.log (2/l) + 2/(κ/s)) +
      (τ*s) * (4*b.a)) ≤ snow b c B τ κ := by
  have U : 0 < b.U := Real.exp_pos _
  have A := ok.age
  let x := B/κ
  have sx : s ≤ x := le.trans ((le_div_iff₀ hk).mpr (mul_le_of_le_one_right (by positivity) hl))
  have hx : 1 ≤ x := hs.trans sx
  have r : 1 + κ/s ≤ 2*x := by
    have : κ/s ≤ 1 := (div_le_one (by positivity)).mpr (hl.trans hs)
    linarith
  have f : l * ((1+κ/s)*Real.log (2/l) + 2/(κ/s)) ≤ 6*x := by
    rw [mul_add, mul_left_comm, div_div_eq_mul_div, mul_div_assoc]
    calc
      _ ≤ (2*x) * 2 + 1 * (2*x) := by
        have : s/κ ≤ x := div_le_div_of_nonneg_right le hk.le
        exact add_le_add (mul_le_mul_of_nonneg r (snowLog hp) (by positivity) (by norm_num))
          (by gcongr)
      _ = _ := by ring
  unfold snow
  rw [mul_add, mul_assoc (c * b.U * b.a^2), mul_add (_ * b.a)]
  apply add_le_add
  · calc
      _ ≤ s * (c * b.U * b.a^2 * (6*x)) := by gcongr
      _ ≤ x * (c * b.U * b.a^2 * (6*x)) := by gcongr
      _ = 6*c * x^2 * b.a * (b.U * b.a) := by ring
      _ ≤ _ := by
        gcongr
        unfold loadFactor
        linarith
  · calc
      _ = 4 * s^2 * b.a * τ := by ring
      _ ≤ _ := by
        have : 4 ≤ loadFactor c := by unfold loadFactor; linarith
        gcongr

/-- Height, drift and shade losses paid by the coarse cap. -/
theorem snowCap {H R C : ℝ} (le : H ≤ loadFactor c * b.U*b.a^2)
    (hr : 1 ≤ R) (budget : lowFactor c ≤ C) :
    R * H + (snow b c B τ κ + (1 + 4*B^2) * (1 + 20*Real.pi) * H) ≤
      b.cap C B τ R κ := by
  have U : 0 < b.U := Real.exp_pos _
  have A := ok.age
  let x := B/κ
  have bx : B ≤ x := (le_div_iff₀ hk).mpr (mul_le_of_le_one_right (by positivity) hl)
  have hx : 1 ≤ x^2 := one_le_pow₀ (hB.trans bx)
  have load : 0 < loadFactor c := by unfold loadFactor; positivity
  let S := snow b c B τ κ
  have pos : 0 < S := by unfold S snow; positivity
  have hl : H ≤ S := by
    calc
      _ ≤ loadFactor c * 1 * b.a * (b.U * b.a) := le.trans_eq (by ring)
      _ ≤ loadFactor c * x^2 * b.a * (b.U * b.a + τ) := by gcongr; linarith
  have extra : (1 + 4*B^2) * (1 + 20*Real.pi) ≤ R * (5*x^2 * (1 + 20*Real.pi)) := by
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hr)
    gcongr
    have : B^2 ≤ x^2 := by gcongr
    linarith
  have p : 1 ≤ R*x^2 := one_le_mul_of_one_le_of_one_le hr hx
  calc
    _ ≤ R*x^2 * S + (R*x^2 * S + R * (5*x^2 * (1 + 20*Real.pi)) * S) := by
      refine add_le_add ?_ (add_le_add (le_mul_of_one_le_left pos.le p)
        (mul_le_mul_of_nonneg extra hl (by positivity) pos.le))
      exact mul_le_mul_of_nonneg (le_mul_of_one_le_right (by positivity) hx) hl
        (by positivity) pos.le
    _ = (7 + 100*Real.pi) * R * x^2 * S := by ring
    _ = b.cap (lowFactor c) B τ R κ := by
      unfold Plate.cap lowFactor S snow x
      ring
    _ ≤ _ := by unfold Plate.cap; gcongr

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
