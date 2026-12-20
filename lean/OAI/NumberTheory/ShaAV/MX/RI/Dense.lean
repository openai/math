module
public import OAI.NumberTheory.ShaAV.MX.RI.Tile

/-!
# Dense packets with short representatives

Set the template degree parameter to `R = (q+1)*T`. The condition
`Fits` holds asymptotically at any fractional target `1 - 1/T`.
The per-step cost is `O(T³)` (we allow `T⁴` in the conclusion).
We insert the pole power as well to get interpolation for normalized
words.
-/

namespace SAV.MX.RI.Alphabet

open MvPowerSeries Taylor Filter

variable {e q T : ℕ}

private lemma eventually_fits (q m : ℕ) (he : 0 < e) (ht : 0 < T) :
    ∀ᶠ n : ℕ in atTop, ∀ N, T * N ≤ (T-1) * e * (m+n) →
      Fits ((q+1)*T) e q n N := by
  let R := (q+1)*T
  have hgap : (R+q)*(T-1)+1 ≤ T*R := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    dsimp [R]
    nlinarith
  filter_upwards [eventually_ge_atTop ((R+q)*((T-1)*e*m) + T*(R*e)^2)]
    with n hn N hN
  have h₁ := Nat.mul_le_mul_left (R+q) hN
  have h₂ := Nat.mul_le_mul_right (e*n) hgap
  change Fits R e q n N
  unfold Fits
  apply Nat.le_of_mul_le_mul_left _ ht
  linarith only [h₁, h₂, hn.trans (Nat.le_mul_of_pos_left n he)]

private lemma fits_bound {R n N : ℕ} (hr : 0 < R) (h : Fits R e q n N) :
    N ≤ e*n := by
  apply Nat.le_of_mul_le_mul_left _ hr
  rw [← mul_assoc]
  refine le_trans ?_ h
  exact le_trans (Nat.mul_le_mul_right N (Nat.le_add_right R q)) (Nat.le_add_right ..)

variable {σ : Type} [Fintype σ]

private lemma stepCost_scale {C L q e x t : ℝ}
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hq : 0 ≤ q) (he : 0 ≤ e) (hx : 0 ≤ x) (ht : 1 ≤ t) :
    stepCost σ C L q e (x*t) ≤ stepCost σ C L q e x * t^4 := by
  have ha : x*t + q ≤ (x+q)*t := by nlinarith
  have hb : x*t + 1 ≤ (x+1)*t := by linarith
  have hc : x*t*e + 1 ≤ (x*e+1)*t := by linarith
  have ht2 : t ≤ t^2 := le_self_pow₀ ht (by decide)
  have ht4 : t ≤ t^4 := le_self_pow₀ ht (by decide)
  have htax : tax σ C L q e (x*t) ≤ tax σ C L q e x * t^2 := by
    apply charge_scale (ht.trans ht2) hC
    · exact ha.trans (by gcongr)
    · rw [mul_assoc, ← mul_pow]
      gcongr
    · rw [mul_right_comm]
      gcongr ?_ * ?_
  apply charge_scale (ht.trans ht4) hC
  · exact ha.trans (by gcongr)
  · unfold setupCost
    have hb' : x*t + 1 ≤ (x+1)*t^2 := hb.trans (by gcongr)
    have hp : 0 ≤ tax σ C L q e x := by unfold tax charge; positivity
    exact (mul_le_mul htax hb' (by positivity) (by positivity)).trans (le_of_eq (by ring))
  · exact hc.trans (by gcongr)

variable {ι : Type} [Fintype ι] {A : Alphabet ι σ} {C L B : ℝ} {z : σ} [NeZero e]

/-- Short representatives for a dense packet multiplied by
a short word power (allowing for normalization). -/
public lemma Axis.dense (h : A.Axis z e q C L) (hB : 0 ≤ B) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ (K : OAI.NumberTheory.ShaFiniteness.Amb) (f : MvPowerSeries σ ℂ), A.K ≤ K → (A.enlarge K).Spells 1 B f →
      ∀ m T : ℕ, 0 < T → ∀ᶠ n : ℕ in atTop,
      ∀ N, T * N ≤ (T-1) * e * (m+n) →
      ∀ d, (A.enlarge K).Jet n (c * T^4 * n) (weights z e) N (monomial d 1 * f^n) := by
  let c₁ := stepCost σ C L q e ((q+1 : ℕ) : ℝ)
  let c₂ := charge σ C 1 B e
  have hc₁ : 0 ≤ c₁ := h.stepCost_nonneg _
  have hc₂ : 0 ≤ c₂ := charge_nonneg h.nonneg zero_le_one hB (by positivity)
  refine ⟨c₁*(1+e) + c₂, by positivity, ?_⟩
  intro K f hK hf m T ht
  filter_upwards [eventually_fits q m (NeZero.pos e) ht, eventually_ge_atTop 1]
    with n hfit hn N hN d
  have hr : 0 < (q+1)*T := by positivity
  apply (h.toGrowth.enlarge hK).lift (hf.pow n)
  intro u hu
  refine ((h.tile hr (hfit N hN) hu).enlarge hK).mono ?_
  have ht' : 1 ≤ (T : ℝ) := by exact_mod_cast ht
  have hb := fits_bound hr (hfit N hN)
  have hd : u.degree ≤ N := by
    rw [map_add] at hu
    exact (degree_le_weight (weights_pos z (NeZero.pos e)) u).trans (by omega)
  rw [le_sub_iff_add_le]
  conv_rhs => rw [add_mul, add_mul]
  apply add_le_add
  · have hs : stepCost σ C L q e (((q+1)*T : ℕ) : ℝ) ≤ c₁ * T^4 := by
      rw [Nat.cast_mul]
      exact stepCost_scale h.nonneg h.nn (by positivity) (by positivity) (by positivity) ht'
    have hn' : (n : ℝ) + N ≤ (1+e : ℝ) * n := by
      rw [add_mul, one_mul]
      gcongr
      exact_mod_cast hb
    exact (mul_le_mul hs hn' (by positivity) (by positivity)).trans (le_of_eq (by ring))
  · refine le_trans (b := c₂*n) (charge_scale (by exact_mod_cast hn) h.nonneg
      (by rw [one_mul]) le_rfl (by exact_mod_cast hd.trans hb)) ?_
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc₂ (one_le_pow₀ ht')) (by positivity)

end SAV.MX.RI.Alphabet
