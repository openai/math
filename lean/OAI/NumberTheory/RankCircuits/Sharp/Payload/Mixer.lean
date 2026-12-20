module

public import OAI.NumberTheory.RankCircuits.Sharp.Payload.Errors
public import OAI.NumberTheory.RankCircuits.Sharp.Payload.Mix
public import OAI.NumberTheory.RankCircuits.Sharp.Payload.Widths

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload

open Real Module NumberField Filter Function

variable {K : Type} [Field K]


namespace Stage

variable [NumberField K] (s : Stage K)

def tolerance (v : ℝ) (sp : Bool) :=
  s.L * exp (v + s.margin sp / 2 - 9*s.g)

lemma tolerant (v sp) : exp (v - 9*s.g) ≤ s.tolerance v sp := by
  unfold tolerance
  calc
    _ ≤ exp (v + s.margin sp / 2 - 9*s.g) :=
      exp_le_exp.mpr (by linarith [s.margin_pos sp])
    _ ≤ _ := le_mul_of_one_le_left (exp_pos _).le s.hL

lemma slack (v sp) : exp v + 12*s.tolerance v sp ≤ exp (v + s.margin sp) := by
  have h : 12 * (s.L * exp (-9*s.g)) ≤ s.margin sp / 2 := by
    have e : 24 * exp (-9*s.g) ≤ exp (-s.g) := soak (by linarith [s.huge])
    linarith [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg s.L), s.useful sp]
  let z := v + s.margin sp / 2
  have hz : exp v ≤ exp z := exp_le_exp.mpr (by unfold z; linarith [s.margin_pos sp])
  calc
    _ = exp v + (12 * (s.L * exp (-9*s.g))) * exp z := by
      unfold tolerance z; rw [sub_eq_add_neg, exp_add]; ring_nf
    _ ≤ exp z + (s.margin sp / 2) * exp z := by gcongr
    _ ≤ exp (s.margin sp / 2) * exp z := by
      linarith [mul_le_mul_of_nonneg_right (add_one_le_exp (s.margin sp / 2)) (exp_pos z).le]
    _ = _ := by rw [← exp_add]; unfold z; ring_nf

lemma tol_scale (k sp) :
    s.tolerance (s.v k) sp = (2:ℝ)^(k*s.L) * s.tolerance s.W sp := by
  simp only [tolerance, sub_eq_add_neg, exp_add, v_exp]
  ring

lemma cube_mix (k sp) (x r : 𝓞 K) (e : K)
    (hx : ∀ σ : Arch K, ‖σ x‖ ≤ exp (s.L*s.z k + s.B*s.L*(s.g+log s.L)))
    (hr : Cube s.W r)
    (he : ∀ σ : Arch K, ‖σ e‖ ≤ 2*s.tolerance s.W sp)
    (hi : ∃ y : 𝓞 K, 2^(k*s.L)*e = y) :
    ∃ y : 𝓞 K, (y : K) = x + 2^(k*s.L)*(r + e) ∧ Cube (s.v k + s.margin sp) y := by
  obtain ⟨z,hz⟩ := hi
  refine ⟨x + (2^(k*s.L)*r + z), ?_, fun σ => ?_⟩
  · rw [mul_add, hz]; rfl
  have bx : |har σ x| ≤ 2*s.tolerance (s.v k) sp := by
    apply (abs_har_le ..).trans
    gcongr
    exact (hx σ).trans ((exp_le_exp.mpr (s.room_x k)).trans (s.tolerant _ _))
  have bz : |har σ z| ≤ 4*s.tolerance (s.v k) sp := by
    apply (abs_har_le ..).trans
    rw [← hz, map_mul, map_pow, map_ofNat, norm_mul, norm_pow, Complex.norm_ofNat,
      tol_scale]
    linarith [mul_le_mul_of_nonneg_left (he σ)
      (show 0 ≤ (2:ℝ)^(k*s.L) by positivity)]
  have br : |har σ (2^(k*s.L)*r)| ≤ exp (s.v k) / 2 := by
    rw [har_pow, abs_mul, abs_of_pos (show 0 < (2:ℝ)^(k*s.L) by positivity),
      v_exp, mul_div_assoc]
    gcongr
    exact hr σ
  rw [map_add, map_add]
  apply (abs_add_le ..).trans
  apply (add_le_add bx ((abs_add_le ..).trans (add_le_add br bz))).trans
  linarith [s.slack (s.v k) sp]

/-- Choose mixer coefficients, simultaneously for a finite response
vocabulary per token. -/
structure Mixer (answer : s.Call → Finset K) (k : ℕ) where
  coeff : s.Call → K
  repr (a y) : ∑ j, coeff j * s.bit a y j.2 = s.boost a y
  output (x : 𝓞 K)
      (hx : ∀ σ : Arch K, ‖σ x‖ ≤ exp (s.L*s.z k + s.B*s.L*(s.g+log s.L)))
      (a y sp) (e : s.Call → K)
      (he : ∀ j, e j ∈ answer j ∧ Half (e j))
      (he' : ∀ j, ‖s.focus j (e j)‖ ≤ exp (s.allowance sp j)) :
    ∃ z : 𝓞 K,
      (z : K) = x + 2^(k*s.L)*(s.boost a y + ∑ j, coeff j * e j) ∧
      Cube (s.v k + s.margin sp) z

lemma mixers [IsTotallyComplex K] (answer) : ∀ᶠ k in atTop, Nonempty (s.Mixer answer k) := by
  let E := (j : s.Call) → {x : answer j // Half x.val}
  let val (e : E) (j) : K := (e j).val
  obtain ⟨h, hsum, leak, clear⟩ := mix
    (fun e => s.raw (val e))
    (fun e => s.raw_half _ (fun j => (e j).property))
    (exp_pos (s.W - 9*s.g))
  have lim : Tendsto (fun k : ℕ => k*s.L) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right k s.lpos) tendsto_id
  filter_upwards [lim.eventually clear] with k hk
  refine ⟨⟨fun j => h j.1 * s.coeff j.2, ?_, ?_⟩⟩
  · intro a y
    simp only [Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum, s.repr]
    rw [← Finset.sum_mul, hsum, one_mul]
  intro x hx a y sp e he he'
  let t : E := fun j => ⟨⟨_,(he j).1⟩,(he j).2⟩
  have eqn : (∑ j : s.Call, h j.1 * s.coeff j.2 * e j) = ∑ v, h v * s.raw (val t) v := by
    simp only [Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum, raw]
    rfl
  rw [eqn]
  apply s.cube_mix _ _ _ _ _ hx (s.boost_cube a y) _ (hk t)
  intro σ
  apply (leak t σ).trans
  rw [two_mul]
  exact add_le_add (s.raw_small sp e he' σ) (s.tolerant ..)

end Stage

end OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
