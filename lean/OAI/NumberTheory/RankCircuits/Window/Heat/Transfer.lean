module

public import OAI.NumberTheory.RankCircuits.Window.Heat.Mixed
public import OAI.NumberTheory.RankCircuits.Window.Growth

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open scoped Topology


/-- Clip-radius schedule. -/
def radius (X x : ℝ) : ℝ := 3 * X^4 + X^3 * clip X x

@[fun_prop] lemma continuous_radius : Continuous fun p : ℝ × ℝ => radius p.1 p.2 := by
  unfold radius; fun_prop

@[fun_prop] lemma measurable_radius : Measurable fun p : ℝ × ℝ => radius p.1 p.2 :=
  continuous_radius.measurable

lemma radius_mem {X : ℝ} (h : 0 ≤ X) (x : ℝ) :
    radius X x ∈ Set.Icc (2 * X^4) (4 * X^4) := by
  have hc := clip_le_left X x
  rw [abs_of_nonneg h, abs_le] at hc
  have hp := pow_nonneg h 3
  unfold radius
  constructor <;> linarith only [
    mul_le_mul_of_nonneg_left hc.1 hp, mul_le_mul_of_nonneg_left hc.2 hp]

variable {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}

private lemma bulk {X d a b M B : ℝ} (hX : 64 ≤ X) (hd : d ≤ X^13)
    (ha : X^7 ≤ a) (hb : X ≤ b)
    (hM : 0 ≤ M) (hm : mass S d ≤ M * exp (d/2)) (hk : |K S θ d| ≤ B) :
    |mixed S θ d a b - K S θ d| ≤ (128*M + 64*B) * exp (-X) := by
  have hX1 : 1 ≤ X := by linarith
  have hx := zero_le_one.trans hX1
  have hB := (abs_nonneg _).trans hk
  apply (mixed_sub_K _ _ _ ((pow_nonneg hx 7).trans ha) (hx.trans hb)).trans
  rw [add_mul]
  apply add_le_add
  · apply (mul_le_mul_of_nonneg_right hm (by positivity)).trans
    calc
      _ = 128*M * exp (d/2 + -(a^2/16)) := by rw [exp_add]; ring
      _ ≤ _ := by
        have h₁ : X ≤ X^13 := le_self_pow₀ hX1 (by decide)
        have h₂ : (X^7)^2 ≤ a^2 := by gcongr
        gcongr
        linarith only [hd, h₁, h₂, mul_le_mul_of_nonneg_right hX (pow_nonneg hx 13), hx]
  · rw [← mul_assoc, mul_comm _ (64:ℝ)]
    gcongr
    have h₁ : X^2 ≤ b^2 := by gcongr
    linarith only [h₁, hx, mul_le_mul_of_nonneg_right hX hx]

lemma transfer_bound {X d a z M B : ℝ} (hX : 64 ≤ X) (hd : d ≤ X^13)
    (ha : 2 * X^4 ≤ a) (hz : 1 ≤ z)
    (hM : 0 ≤ M) (hm : mass S d ≤ M * exp (d/2)) (hk : MixedBound S θ d B) :
    |(∫ x, mixed S θ d a (z * radius X x) ∂gauss) - K S θ d| ≤
      (128*M + 72*B) * exp (-X) := by
  have h₁ : 1 ≤ X := by linarith
  have hx : 0 < X := by linarith
  have hB := (abs_nonneg _).trans hk.1
  let t := z * X^3
  let u := √(1+t^2)
  have ht : X^3 ≤ t := le_mul_of_one_le_left (by positivity) hz
  have ht' := (one_le_pow₀ h₁).trans ht
  have hu : 0 < u := by unfold u; positivity
  have hu' : u^2 = 1+t^2 := sq_sqrt (by positivity)
  have tu : t ≤ u := by nlinarith only [hu, hu']
  have ut : u ≤ 3*t := by nlinarith only [hu, hu', ht']
  let b := (3*t*X)/u
  have hub : u*b = 3*t*X := mul_div_cancel₀ _ hu.ne'
  have hb : X ≤ b := (le_div_iff₀ hu).mpr (by rw [mul_comm X]; gcongr)
  let f (x : ℝ) :=
    mixed S θ d a (z * radius X x) - mixed S θ d a (u*b + t*x)
      + mixed S θ d (u*a + t*x) b - K S θ d
  have heq : ∫ x, f x ∂gauss =
      (∫ x, mixed S θ d a (z * radius X x) ∂gauss) - K S θ d := by
    have i₁ : Integrable (fun x => mixed S θ d a (z * radius X x)) gauss :=
      intable_c (by fun_prop) B (fun _ => hk.2 ..)
    have i₂ : Integrable (fun x => mixed S θ d a (u*b + t*x)) gauss :=
      intable_c (by fun_prop) B (fun _ => hk.2 ..)
    have i₃ : Integrable (fun x => mixed S θ d (u*a + t*x) b) gauss :=
      intable_c (by fun_prop) B (fun _ => hk.2 ..)
    unfold f
    rw [integral_sub _ (integrable_const _), integral_add _ i₃,
      integral_sub i₁ i₂, integral_const, probReal_univ, one_smul,
      mixed_heat S θ d a b t hu hu', sub_add_cancel]
    · exact i₁.sub i₂
    · exact (i₁.sub i₂).add i₃
  have hf (x : ℝ) : |f x| ≤ 4*B := by
    unfold f
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hk.1,
      abs_le.mp (hk.2 a (z * radius X x)), abs_le.mp (hk.2 a (u*b + t*x)),
      abs_le.mp (hk.2 (u*a + t*x) b)]
  have hf' (x : ℝ) (h : |x| ≤ X) : |f x| ≤ (128*M + 64*B) * exp (-X) := by
    have : z * radius X x = u*b + t*x := by
      rw [radius, clip_of_abs_le h, hub]
      unfold t
      ring
    unfold f
    rw [this, sub_self, zero_add]
    apply bulk hX hd _ hb hM hm hk.1
    have ht0 := zero_le_one.trans ht'
    calc
      _ = X^3 * X^4 := by ring
      _ ≤ t * X^4 := by gcongr
      _ = t * (2 * X^4) + t * (-(X^4)) := by ring
      _ ≤ _ := by
        have : -(X^4) ≤ x := (neg_le_neg (le_self_pow₀ h₁ (by decide))).trans (abs_le.mp h).1
        gcongr
  rw [← heq]
  apply (gauss_split hx.le (by positivity) hf hf').trans
  have he : exp (-(X^2/8)) ≤ exp (-X) := by
    apply exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right hX hx.le, hx]
  linarith only [mul_le_mul_of_nonneg_left he hB]

theorem transfer (hf : KernelFacts S) (hp : MixedPoly S θ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X in atTop, ∀ d ∈ Set.Icc 0 (X^13), ∀ a ≥ 2 * X^4, ∀ z ≥ 1,
      |(∫ x, mixed S θ d a (z * radius X x) ∂gauss) - K S θ d| ≤ ε := by
  obtain ⟨C,n,hC,hk⟩ := hp
  obtain ⟨M,hM,hm⟩ := hf.patch_mass
  have hp : PowGrowth (fun X => 128*M + 72*(C*(1+X^13)^n)) := by fun_prop
  filter_upwards [eventually_ge_atTop 64, hp.decay.eventually (ge_mem_nhds he)]
    with X hX he d hd a ha z hz
  apply (transfer_bound hX hd.2 ha hz hM.le (hm d) _).trans he
  apply (hk d hd.1).mono
  have := hd.1
  gcongr
  exact hd.2

end OAI.NumberTheory.RankCircuits.Window
