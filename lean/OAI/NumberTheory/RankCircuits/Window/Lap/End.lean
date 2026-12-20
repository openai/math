module

public import OAI.NumberTheory.RankCircuits.Window.Lap.Scalar
public import OAI.NumberTheory.RankCircuits.Window.Lap.Short

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open scoped Topology


open Lap

variable (S : Set Nat.Primes)

def testProf (X z : ℝ) (J : ℝ → ℝ) :=
  profiles (profile S X z 0 J 1) (profile S X z 0 J (-1))

def rankProf (X z r : ℝ) (J : ℝ → ℝ) :=
  let f := profile S X z (width^2*r) J 1
  profiles f f

def LargeBounds (θ : Nat.Primes → ℝ) (r : ℕ) : Prop :=
  ∀ c : ℝ, c < r → ∃ c' ≥ c, ∃ k : ℕ, 11 ≤ k ∧
    ∀ᶠ X in atTop, ∃ z J, HeatAvg S θ X J ∧ |z| ≤ X^11 ∧
      SepBound (X^(k+3)) (X^10) (testProf S X z J) ∧
      SepBound (X^(k+3)) (X^k) (rankProf S X z c' J)

private lemma combine {s t ε P Q R W I J : ℝ}
    (hs : 0 < s) (ht : 4*s ≤ t) (he : 0 < ε)
    (h : P + Q + 2 * (s/(s+t)*R + t/(s+t)*W) ≤ 0)
    (hp : 0 + 1*I ≤ P + 6*ε)
    (hq : 0 + 1*J ≤ Q + 6*ε)
    (hr : 0 + -1*I ≤ R + 6*ε)
    (hw : 0 + -1*J ≤ W + 6*ε) :
    I ≤ J + 48*ε := by
  have hp' : 0 < t := by linarith
  have hd : 0 < t-s := by linarith
  field_simp at h
  apply le_of_mul_le_mul_left _ hd
  linarith only [h,
    mul_le_mul_of_nonneg_left (add_le_add hp hq) (add_nonneg hs.le hp'.le),
    mul_le_mul_of_nonneg_left hr hs.le, mul_le_mul_of_nonneg_left hw hp'.le,
    mul_le_mul_of_nonneg_right (show 3*s ≤ t by linarith) he.le]

private lemma scaled {θ r} (hf : KernelFacts S) (hp : MixedPoly S θ) (hb : LargeBounds S θ r)
    {c ε : ℝ} (hc : c < r) (he : 0 < ε) :
    ∀ᶠ X in atTop, (X^12)⁻¹ * lap (K S θ) (X^12)⁻¹ ≤ -(width^2)*c + 58*ε := by
  obtain ⟨c',hc',k,hk,h⟩ := hb c hc
  filter_upwards [h, Thin.lift_law (k+3), short_score hf hp he,
    scalar_score hf 11 0 he, scalar_score hf (k+1) 0 he, scalar_score hf (k+1) (width^2*c') he,
    eventually_ge_atTop 4] with X h lift short testS testT rankT hX
  obtain ⟨z,J,hj,hz,htest,hrank⟩ := h
  have hx : 0 < X := by linarith only [hX]
  have hx1 : 1 ≤ X := by linarith only [hX]
  let s := X^12
  let t := X^(k+1+1)
  let U := X^(k+3)
  have hs : 0 < s := by unfold s; positivity
  have ht : 0 < t := by unfold t; positivity
  have hu : X^13 ≤ U := pow_le_pow_right₀ hx1 (by omega)
  have hpow : X^11 ≤ X^(k+1) := pow_le_pow_right₀ hx1 (by omega)
  have hst : 4*s ≤ t := calc
    _ ≤ X*s := by gcongr
    _ = X^13 := by unfold s; ring
    _ ≤ t := pow_le_pow_right₀ hx1 (by omega)
  have hD (n : ℕ) : |X * X^n| ≤ X^(n+1) := by rw [abs_of_pos (by positivity), ← pow_succ']
  specialize testS hu (hD 10) hz hj.cont
  specialize testT (U := U) le_rfl ((hD 10).trans hpow) (hz.trans hpow) hj.cont
  specialize rankT (U := U) le_rfl (hD k) (hz.trans hpow) hj.cont 1
  have cont c i := cont_profile S hj.cont X z c i
  have hs' : score s U 0 J ≤ score t U 0 J + 48*ε :=
    combine hs hst he
      (law_test (cont 0 1) (cont 0 (-1)) (lift _ (by positivity) _ htest) hs ht)
      (testS 1) (testT 1) (testS (-1)) (testT (-1))
  have ht' := law_rank (cont (width^2*c') 1) (lift _ (by positivity) _ hrank) ht
  linarith only [hs',ht',rankT,short hj hu, mul_le_mul_of_nonneg_left hc' (sq_nonneg width)]

theorem radial_of_large {θ r} (hf : KernelFacts S) (hp : MixedPoly S θ) (hb : LargeBounds S θ r) :
    RadialScores S θ r := by
  refine ⟨hp.poly_K, fun c hc => ?_⟩
  obtain ⟨c',hcc,hc'⟩ := exists_between hc
  have he : 0 < width^2*(c'-c)/58 :=
    div_pos (mul_pos (pow_pos width_pos _) (sub_pos.mpr hcc)) (by norm_num)
  have hl : Tendsto (fun σ : ℝ => σ⁻¹ ^ ((12:ℕ):ℝ)⁻¹) (𝓝[>] 0) atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_inv_nhdsGT_zero
  filter_upwards [hl.eventually (scaled S hf hp hb hc' he), self_mem_nhdsWithin] with σ h hσ
  rw [rpow_inv_natCast_pow (inv_nonneg.mpr (Set.mem_Ioi.mp hσ).le) (by decide), inv_inv] at h
  exact h.trans (by apply le_of_eq; ring)

end OAI.NumberTheory.RankCircuits.Window
