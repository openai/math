module
public import OAI.NumberTheory.ShaFiniteness.Initial.RiseRange
public import OAI.NumberTheory.RankCircuits.Prism
import OAI.NumberTheory.RankCircuits.Spindle.Prism

/-!
# Separation lag
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init.Play
open Filter OAI.NumberTheory.RankCircuits NSA Growth Square HX

set_option synthInstance.maxSize 4096

variable (u : Play) (s : Stamp) (p : Nat.Primes)

theorem ram_lb (h : ¬ Unram u.d.K p) :
    Real.log p.val / 2 ≤ diffLog u.d.K p := by
  let := prismAPI
  obtain ⟨P,_⟩ := PrismAPI.fine (Classical.ofNonempty : FinEmb u.d.K p) 0 1 zero_lt_one
  exact P.ram_lb h

def chip (u : Play) (p : Nat.Primes) : ℕ := ⌈diffLog u.d.K p / Real.log p.val⌉₊

theorem sepBill_eq :
    u.z.sepBill (lip s) (std p) = 2 * (lip s).m u.z.n * std (u.chip p) := by
  standardize; rfl

theorem sub_unram (h : Unram u.d.K p) :
    u.z.Sub (lip s) (std p) .sep .canon := by
  have a := u.z.sub_sep (lip s) (std p)
  rw [u.sepBill_eq, chip, h.diffLog_eq, zero_div, Nat.ceil_zero] at a
  rwa [show ((2 * (lip s).m u.z.n * std 0 : ℕˢ) : ℤˢ) = 0 by standardize; simp,
    Mode.twist_zero] at a

theorem m_hasSt : HasSt (((lip s).m u.z.n : ℝˢ) / u.z.n) s.t := by
  apply (HasSt.of_std s.t).of_approx
  have a : (lip s).t * u.z.n ≤ ((lip s).m u.z.n : ℝˢ) ∧
      ((lip s).m u.z.n : ℝˢ) < (lip s).t * u.z.n + 1 := by
    standardize
    rw [mul_comm s.t]
    exact ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (mul_nonneg (by positivity) s.t_pos.le)⟩
  rw [←lip_t]
  have hn : (u.z.n : ℝˢ) ≠ 0 := by trop
  rw [show (lip s).t = (lip s).t * u.z.n / (u.z.n : ℝˢ) by rw [mul_div_cancel_right₀ _ hn]]
  rw [AlmostEq, ←sub_div]
  trop

theorem sepBill_hasSt :
    HasSt (u.z.fare (std p) (u.z.sepBill (lip s) (std p)))
      (s.t * (2 * u.chip p * Real.log p.val)) := by
  convert (u.m_hasSt s).mul (HasSt.of_std (2 * u.chip p * Real.log p.val)) using 1
  rw [u.sepBill_eq]
  standardize; push_cast; ring

theorem chip_le (h : ¬ Unram u.d.K p) :
    (u.chip p : ℝ) * Real.log p.val ≤ 2 * diffLog u.d.K p := by
  rw [←le_div_iff₀ (prime_log_pos p), chip, mul_div_assoc]
  have a : 1/2 ≤ diffLog u.d.K p / Real.log p.val := by
    rw [le_div_iff₀ (prime_log_pos p)]; linarith [u.ram_lb p h]
  generalize diffLog u.d.K p / Real.log p.val = x at *
  by_cases hx : x ≤ 1
  · have : ⌈x⌉₊ ≤ 1 := Nat.ceil_le.mpr (by simpa)
    exact le_trans (show (⌈x⌉₊ : ℝ) ≤ 1 by exact_mod_cast this) (by linarith)
  linarith [Nat.ceil_lt_add_one (show 0 ≤ x by linarith)]

theorem roll_sepBill (h : ¬ Unram u.d.K p) {w} (hw : s.ram u.d p < w) :
    (u.z.Y (lip s) (std p) .sep).rollIm (u.z.G.res (std w)) ≤
      (u.z.powY (lip s) (std p) .sep (u.z.sepBill (lip s) (std p))).range := by
  apply u.z.le_powY_range (u.lip_live s) (u.has p) u.z.valid_sep (by trop)
  rw [lip_a]
  refine .of_le (hasSt_lt ((u.sepBill_hasSt s p).add (lip_flag s p (.inr rfl)))
    ((HasSt.of_std w).mul (HasSt.of_std s.a)) ?_).le
  rw [Stamp.ram, div_lt_iff₀ s.pos] at hw
  apply lt_of_le_of_lt _ hw
  rw [←mul_add]
  exact (mul_le_mul_of_nonneg_left
    (show _ ≤ 6 * diffLog u.d.K p by linarith [u.ram_lb p h, u.chip_le p h]) s.t_pos.le).trans
    (by apply le_of_eq; ring)

theorem range_changeY {w} (hw : s.ram u.d p < w) :
    (u.z.Y (lip s) (std p) .sep).rollIm (u.z.G.res (std w)) ≤
      (u.z.changeY (lip s) (std p) .canon .sep).range := by
  have a : _ = u.z.powY (lip s) (std p) .sep (u.z.sepBill (lip s) (std p)) :=
    u.z.changeY_fly (u.lip_live s) (u.has p) u.z.valid_sep u.z.valid_canon u.z.valid_sep
      (u.sub _ _ (.inl rfl)) (u.z.flies_to_sub (u.z.sub_sep _ _) (u.z.flies_twist ..))
  apply le_trans (b := (u.z.powY (lip s) (std p) .sep (u.z.sepBill (lip s) (std p))).range)
  · by_cases h : Unram u.d.K p
    · rw [u.sepBill_eq, chip, h.diffLog_eq, zero_div, Nat.ceil_zero,
        show 2 * (lip s).m u.z.n * std 0 = 0 by standardize; simp,
        u.z.powY_zero (u.lip_live s) (u.has p) u.z.valid_sep]
      intro _ x _
      simp [hx_mem]
    exact u.roll_sepBill s p h hw
  rw [←a, Hom.range, Hom.image_comp]
  exact Hom.image_mono _ le_top

end OAI.NumberTheory.ShaFiniteness.Init.Play
