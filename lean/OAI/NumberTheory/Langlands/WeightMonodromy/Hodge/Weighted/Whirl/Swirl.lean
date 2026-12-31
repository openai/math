module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Motion
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Whirl

/-!
# Subdivision into traveling windows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

open Real _root_.Filter

namespace Whirl

open Sight ArithmeticGeometry.Langlands.Adic

structure Wind (p : ℕ) (s : Stage) (W : PosReal) where
  w : PosReal
  v : PosReal
  n : ℕ+
  n_ge : s.m ≤ n
  W_eq : W.val = (n : ℕ) * w.val
  w_eq : w.val = s.denom p * v.val
  w_le : w.val ≤ 1 / U p s.m ^ 97
  v_tiny : tiny p s.m ≤ v.val

namespace Permit

variable {p : ℕ} [Fact p.Prime] {s : Stage} {W : PosReal} {L : ℝ}
variable (h : Permit p L s.m s.m)
include h

private theorem den : tiny p s.m * s.denom p ≤ 1 / (2 * U p s.m ^ 97) := by
  have hU : 0 < U p s.m := U_pos
  rw [tiny, Stage.denom, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  change _ * (U p s.m * (s.m : ℝ)^16) ≤ _
  have room : 2 * (s.m : ℝ)^16 ≤ U p s.m := calc
    _ ≤ T s.m * T s.m ^ 4 := by
      rw [show T s.m ^ 4 = (s.m : ℝ)^16 from (pow_mul _ 4 4).symm]
      gcongr
      exact ((by norm_num : (2 : ℝ) ≤ 100).trans h.wide).trans h.toT
    _ ≤ _ := by rw [← pow_succ']; exact h.slack (by decide)
  field_simp
  linarith only [room]

theorem wind (hW : 1 ≤ W.val) : Nonempty (Wind p s W) := by
  let Z := U p s.m ^ 97
  have hm : (s.m : ℝ) ≤ Z :=
    h.toT.trans (h.T_H.trans (h.H_U.trans (le_self_pow₀ U_one (by decide))))
  have hZ : 0 < Z := zero_lt_one.trans_le (h.m_one.trans hm)
  have hmul := hm.trans (le_mul_of_one_le_left hZ.le hW)
  let n := ⌈W.val * Z⌉₊
  have low : W.val * Z ≤ n := Nat.le_ceil _
  have high : (n : ℝ) ≤ W.val * (2 * Z) := by
    have := (Nat.ceil_lt_add_one (mul_pos W.property hZ).le).le
    unfold n
    linarith only [this, h.m_one.trans hmul]
  have ge : s.m ≤ n := Nat.cast_le.mp (hmul.trans low)
  have hn := s.m_pos.trans_le ge
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hd : (0 : ℝ) < s.denom p := by exact_mod_cast s.denom_pos p
  have hw := div_pos W.property hn'
  refine ⟨⟨⟨_, hw⟩, ⟨_, div_pos hw hd⟩, ⟨n, hn⟩, ge,
    (mul_div_cancel₀ _ hn'.ne').symm, (mul_div_cancel₀ _ hd.ne').symm,
    (div_le_div_iff₀ hn' hZ).mpr (by simpa using low),
    (le_div_iff₀ hd).mpr (h.den.trans ?_)⟩⟩
  exact (div_le_div_iff₀ (mul_pos (by norm_num) hZ) hn').mpr (by simpa using high)

end Permit

variable {p : ℕ} [Fact p.Prime] {s : Stage} {W : PosReal}

lemma Wind.v_le (a : Wind p s W) : a.v.val ≤ a.w.val := by
  rw [a.w_eq]
  exact le_mul_of_one_le_left a.v.property.le (by exact_mod_cast s.denom_pos p)

namespace Permit

variable {G : Type} {d : Drift p} {q : d.Trial} {L : ℝ}
variable (h : Permit p L s.m s.m)
include h

lemma reach : 100 * s.m * (1 / U p s.m ^ 97) ≤
    U p s.m ^ 4 * exp (-y p s.m - L) := by
  have hU : 0 < U p s.m := U_pos
  rw [exp_sub, exp_neg, exp_y]
  field_simp
  have hr : 100 * s.m * exp L ≤ U p s.m := calc
    _ ≤ T s.m * T s.m * T s.m := by
      have := h.T_pos
      gcongr
      · exact h.wide.trans h.toT
      · exact h.toT
      · exact h.span
    _ ≤ _ := by rw [← pow_two, ← pow_succ]; exact h.slack (by decide)
  linarith only [hr]

theorem mobile (a : Wind p s W) (hq : AllowedTrial s q) (x : Marker G)
    (hu : Ordered p s.m s.m x.order) (hl : -y p s.m - L ≤ x.left) :
    Mobile q a.w a.v s.m x := by
  have hc : 1 ≤ q.contact := le_trans (by
    rw [Stage.contact, Nat.cast_pow]
    exact one_le_pow₀ h.m_one) hq.contact
  have hh : 100 * s.m * a.w.val ≤ x.order * exp x.left * q.contact := calc
    _ ≤ 100 * s.m * (1 / U p s.m ^ 97) := by gcongr; exact a.w_le
    _ ≤ _ := h.reach.trans (by
      have := x.order_pos
      apply le_trans _ (le_mul_of_one_le_right (by positivity) hc)
      gcongr
      exact hu.1)
  constructor
  · simpa [offT, hq.dt] using hh
  · simp [offC, hq.dc]
    apply le_trans _ hh
    gcongr
    exact a.v_le

/-- Enough precision to transport field labels. -/
theorem clear (hq : AllowedTrial s q) (hG : Nat.card G ≤ p^(s.m^3)) : Clear q G := by
  refine ⟨_, hG, le_trans ?_ hq.contact⟩
  rw [Stage.contact, Nat.cast_pow, Nat.cast_pow]
  have hl : (s.m : ℝ)^3 + 2 ≤ (s.m : ℝ)^4 := by
    rw [pow_succ _ 3]
    nlinarith only [h.wide, one_le_pow₀ (n := 3) h.m_one]
  rw [show 8 = 4+4 from rfl, pow_add]
  gcongr
  exact h.wide.trans h.toT

end Permit

end Whirl
end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
