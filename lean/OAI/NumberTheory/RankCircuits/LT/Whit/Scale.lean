module
public import OAI.NumberTheory.RankCircuits.LT.Whit.Drum
public import OAI.NumberTheory.RankCircuits.LT.Whit.Whistle
public import OAI.NumberTheory.RankCircuits.LT.Whit.Notes

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2
open Nat (Primes)

variable {K : Type} [Field K] [NumberField K]

namespace Verse
open Outer UpperHalfPlane CongruenceSubgroup
open scoped ModularForm Manifold Matrix

variable {S : Set Primes} {ω : (Ade ℚ)ˣ →* ℂ}
variable {t : Primes → ℂ} {f : GL2 (Ade ℚ) → ℂ}

private def high (a : ℚˣ) : ℂ := Real.sqrt (a.val : ℝ)

private def loud (f : GL2 (Ade ℚ) → ℂ) (a : ℚˣ) :=
  high a * note f a 1

namespace Royal
variable (h : Royal S ω t f)
include h

private lemma loud_recur (st : Stamp S ω) {p} (hp : p ∈ S)
    (a : ℚˣ) (n : ℕ) (en : a.val = n) :
    loud f (a * pulse p) + tri p * loud f (a / pulse p) = t p * loud f a := by
  let v : Spot ℚ (some p) := default
  have pp : 0 < (p:ℝ) := by exact_mod_cast p.prop.pos
  have sn : (Real.sqrt (p:ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr pp).ne'
  have ha : ‖(a.val:v.F)‖ ≤ 1 := by rw [en, Rat.cast_natCast]; exact IsUltrametricDist.norm_natCast_le_one ..
  have r := h.recur hp v a ha 1
  have plus : high (a * pulse p) = high a * (Real.sqrt (p:ℝ) : ℂ) := by
    simp [high, Real.sqrt_mul' _ pp.le]
  have minus : high (a / pulse p) = high a / (Real.sqrt (p:ℝ) : ℂ) := by
    simp [high, Real.sqrt_div' _ pp.le]
  have sq : (p:ℂ) = (Real.sqrt (p:ℝ) : ℂ)^2 := by
    exact_mod_cast (Real.sq_sqrt pp.le).symm
  rw [sq] at r
  unfold loud
  rw [plus, minus, ← st.values p hp v]
  field_simp
  linear_combination -high a * r

private lemma depleted (st : Stamp S ω) (b : ℕ → ℂ) (one : b 1 = 1) (c : ℂ)
    (scale : ∀ (a : ℚˣ) (n : ℕ), a.val = n → b n = c * loud f a) :
    Depleted t S b := by
  refine ⟨one, ?_, ?_⟩
  · intro p hp n hn
    let a := Units.mk0 (n:ℚ) (by positivity)
    have en : a.val = n := rfl
    rw [scale (a * pulse p) _ (by simp [en, mul_comm]), scale a n en, mul_left_comm (t p),
      ← h.loud_recur st hp a n en, mul_add]
    congr 1
    rw [mul_left_comm c (tri p)]
    split
    next d =>
      rw [scale (a / pulse p) _ (by simp [Nat.cast_div d (Nat.cast_ne_zero.mpr p.prop.ne_zero), en])]
    next d =>
      let v : Spot ℚ (some p) := default
      have z : note f (a / pulse p) 1 = 0 := by
        by_contra ne
        have r := h.note_integral hp v _ _ ne
        rw [Units.val_div_eq_div_val, en, val_pulse, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
          norm_div, div_le_one v.norm_p_pos, (norm_nat_one v n).mpr d] at r
        exact v.norm_p_lt_one.not_ge r
      simp [loud, z]
  · intro p hp n hn
    let v : Spot ℚ (some p) := default
    let a := Units.mk0 ((p.val*n : ℕ) : ℚ) (Nat.cast_ne_zero.mpr (mul_pos p.prop.pos hn).ne')
    rw [scale a _ rfl, loud, h.note_bad hp v, mul_zero, mul_zero]
    rw [Units.val_mk0, Rat.cast_natCast]
    exact lt_of_le_of_ne (IsUltrametricDist.norm_natCast_le_one ..) (fun e => (norm_nat_one ..).mp e (dvd_mul_right ..))

lemma goodOne [Arch.Zenith] (st : Stamp S ω) (hs : S ∈ cofinite) : GoodOne t S := by
  obtain ⟨M, F, pos, d, g, s⟩ := h.shines st hs
  let c := (key F 1)⁻¹
  refine ⟨M, c • F, pos, d, ?_, ?_⟩
  · intro γ hm
    change (c • ⇑F) ∣[(1:ℤ)] γ = _ • c • ⇑F
    rw [ModularForm.SL_smul_slash, g γ hm, smul_comm]
  · change Depleted _ _ (fun n => (qExpansion 1 (c • ⇑F)).coeff n)
    simp only [ModularForm.qExpansion_smul zero_lt_one (strictPeriod M), PowerSeries.coeff_smul, smul_eq_mul]
    refine h.depleted st (fun n => c * key F n) (inv_mul_cancel₀ (h.first s)) (c / gleam Complex.I) ?_
    intro a n en
    rw [loud, high, h.solo s a n en, mul_comm _ (gleam _), ← mul_assoc, gleam, div_mul_cancel₀ _ (Complex.exp_ne_zero _)]

end Royal
end Verse

theorem whistle [Arch.Zenith] : Whistle where
  band _ occ pads := by
    obtain ⟨_, h⟩ := Verse.crown_exists occ pads
    exact h.band
  goodOne hs occ pads sq od vals := by
    obtain ⟨_, h⟩ := Verse.crown_exists occ pads
    exact h.goodOne ⟨occ.principal, sq, od _, vals⟩ hs
