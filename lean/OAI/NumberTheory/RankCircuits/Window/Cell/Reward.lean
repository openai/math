module

public import OAI.NumberTheory.RankCircuits.Window.Cell.Profile
public import OAI.NumberTheory.RankCircuits.Window.Rail.Average

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open scoped Topology


lemma cov_colored (θ : Nat.Primes → ℝ) (χ : Color) (q : PPIdx) (a b : ℝ) :
    clipCov (ppAngle (colored θ χ) q) a b = hue χ q * clipCov (ppAngle θ q) a b := by
  have eq (φ : ℝ) : clipCov φ a b =
      ∫ v, clip a v.1 * clip b (cos φ * v.1 + sin φ * v.2) ∂gauss.prod gauss :=
    (int_map (pair_mp φ) (fun v => clip a v.1 * clip b v.2) (by fun_prop)).symm
  rw [eq, eq, ← integral_const_mul]
  congr 1
  ext v
  unfold hue ppAngle colored
  split
  · unfold ppow
    split
    · push_cast
      rw [mul_add, cos_add_two_pi, sin_add_two_pi]
      ring
    · simp [-neg_add_rev, ← neg_add, clip_neg]
  · simp

namespace Palette

variable (P : Palette) (X : ℝ)

lemma covAvg_colored (θ : Nat.Primes → ℝ) (χ : Color) (q : PPIdx) (t : ℝ) :
    P.covAvg (ppAngle (colored θ χ) q) t =
      hue χ q * P.covAvg (ppAngle θ q) t := by
  unfold covAvg
  rw [← integral_const_mul]
  simp_rw [cov_colored, mul_left_comm (hue χ q) (P.ff _)]

@[fun_prop] lemma meas_payoff (h : ℝ) :
    Measurable (fun x : Two × ℝ × ℝ => P.payoff X h x.1 x.2.1 x.2.2) := by
  unfold payoff; fun_prop

lemma payoff_bdd (h : ℝ) : ∃ B, ∀ a u v, |P.payoff X h a u v| ≤ B := by
  have hb := bank_nonneg X
  have hc := P.cap_pos
  have hj := jitter_pos X
  have hw := jitWeight_nonneg X
  let b₀ := bank X * 2
  let c₀ := 2*P.cap
  let d₀ := c₀ / jitter X
  refine ⟨(2*2)*(b₀*b₀ + |h| *(c₀*c₀) + jitWeight X*(d₀*d₀)), fun a u v => ?_⟩
  have hc' (s w) : |clip (P.C s) w| ≤ c₀ :=
    (clip_le_left ..).trans (by rw [abs_of_pos (P.C_pos _)]; exact P.C_le _)
  have hd' (s w) : |clip (P.C s / jitter X) w| ≤ d₀ :=
    (clip_le_left ..).trans (by
      rw [abs_of_pos (div_pos (P.C_pos _) hj)]
      exact div_le_div_of_nonneg_right (P.C_le _) hj.le)
  rw [payoff, abs_mul, abs_of_pos (P.ff_pos _)]
  apply mul_le_mul (P.ff_le _) _ (abs_nonneg _) (by norm_num)
  apply (abs_add_le ..).trans
  apply add_le_add
  · apply (abs_add_le ..).trans
    rw [abs_mul, abs_mul, abs_mul]
    gcongr
    · exact P.abs_b ..
    · exact P.abs_b ..
    · exact hc' ..
    · exact hc' ..
  · rw [abs_mul, abs_mul, abs_of_nonneg hw]
    gcongr <;> exact hd' ..

lemma int_bankProd :
    ∫ a, P.fb X a.1 * P.fb X a.2 ∂P.two = P.zCoeff X := by
  rw [integral_prod_mul, zCoeff, bankAvg, sq]

def payMean (h : ℝ) (v : ℝ × ℝ) :=
  ∫ a, P.payoff X h a v.1 v.2 ∂P.two

lemma pay_quarter (h u v : ℝ) :
    P.payMean X h (u,v) + P.payMean X h (v,-u) = 2 * P.zCoeff X := by
  obtain ⟨B,hB⟩ := P.payoff_bdd X h
  have hi u v : Integrable (fun a => P.payoff X h a u v) P.two :=
    intable_c (Measurable.aestronglyMeasurable (by fun_prop)) B (fun _ => hB ..)
  have hi' : Integrable (fun a => P.payoff X h a.swap v (-u)) P.two :=
    P.swap.integrable_comp_of_integrable (hi _ _)
  unfold payMean
  dsimp only
  rw [← int_map P.swap _ (hi v (-u)).aestronglyMeasurable,
    ← integral_add (hi _ _) hi', ← int_bankProd, ← integral_const_mul]
  congr 1
  ext a
  simp only [payoff, ff, Prod.fst_swap, Prod.snd_swap, clip_neg, fb]
  ring

lemma measurable_payMean (h : ℝ) : Measurable (P.payMean X h) := by
  unfold payMean
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  unfold Function.uncurry
  fun_prop

lemma int_pay (h φ : ℝ) :
    ∫ v, P.payMean X h v ∂pair φ =
      P.zCoeff X + h * P.covAvg φ 1 + jitWeight X * P.covAvg φ (jitter X) := by
  let F (t : ℝ) (a : Two) := P.ff a * clipCov φ (P.C a.1 / t) (P.C a.2 / t)
  have eq (a : Two) :
      ∫ v, P.payoff X h a v.1 v.2 ∂pair φ =
        P.fb X a.1 * P.fb X a.2 + h * F 1 a + jitWeight X * F (jitter X) a := by
    unfold payoff F clipCov
    rw [integral_const_mul, integral_add _ ((clip_prod_int _ _).const_mul _),
      integral_add (integrable_const _) ((clip_prod_int _ _).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
      div_one, div_one]
    · unfold fb ff; ring
    · exact (integrable_const _).add ((clip_prod_int _ _).const_mul _)
  have i₁ : Integrable (fun a => P.fb X a.1 * P.fb X a.2) P.two :=
    (P.fb_int _).mul_prod (P.fb_int _)
  have i₂ (t) : Integrable (F t) P.two := P.intable_cov ..
  unfold payMean
  rw [integral_integral_swap]
  · simp_rw [eq]
    rw [integral_add _ ((i₂ _).const_mul _), integral_add i₁ ((i₂ 1).const_mul _),
      int_bankProd, integral_const_mul, integral_const_mul]
    · rfl
    · exact i₁.add ((i₂ _).const_mul _)
  · obtain ⟨B,hB⟩ := P.payoff_bdd X h
    exact intable_c (Measurable.aestronglyMeasurable
      (by unfold Function.uncurry; fun_prop)) B (fun _ => hB ..)

variable {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}

lemma mean_reward (R : Tracks S θ) (χ : Color) (q : PPIdx) (hq : q.1 ∈ S)
    (ht : TraceAngle q.1 (θ q.1)) (x y i : ℝ) :
    TwinMean P.law (P.reward X R χ q x y i)
      (tent (y-x-shift q) * (P.zCoeff X + i * P.covAvg (ppAngle (colored θ χ) q) 1 +
        jitWeight X * P.covAvg (ppAngle θ q) (jitter X))) := by
  let φ := ppAngle θ q
  let h := i * hue χ q
  obtain ⟨B,hB⟩ := P.payoff_bdd X h
  let lo := max x (y-shift q)
  let hi := min x (y-shift q) + width
  let μ (t : ℝ) := (R.rail q.1 hq).strip (Set.Ioc (t+lo) (t+hi))
  have (t : ℝ) : IsFiniteMeasure (μ t) := by unfold μ; infer_instance
  let F (t : ℝ) (a : Two) (z : RailPoint) :=
    P.payoff X h
      (P.atStyle (z.1 - (t+x)) a.1, P.atStyle (z.1 + shift q - (t+y)) a.2)
      z.2.1 (rot φ z.2).1
  have hF (t) : Integrable (Function.uncurry (F t)) (P.two.prod (μ t)) :=
    intable_c (Measurable.aestronglyMeasurable
      (by unfold Function.uncurry F; fun_prop)) B (fun _ => hB ..)
  rw [show P.reward X R χ q x y i =
      (fun t a => ∫ z, F t a z ∂μ t) by
    funext t a
    rw [reward, Tracks.strip, dite_eq_left hq, stripe,
      add_assoc t (min _ _) width]]
  refine ⟨fun t => (hF t).integral_prod_left, ?_⟩
  have hφ : φ = θ q.1 ∨ φ = 2 * θ q.1 := by
    unfold φ ppAngle ppow; split <;> simp
  rw [covAvg_colored, ← mul_assoc, ← int_pay,
    show tent (y-x-shift q) = max (hi-lo) 0 by
      unfold hi lo tent; congr 1; grind]
  apply ((R.rail q.1 hq).avg ht (P.measurable_payMean X h)
    (fun _ => abs_int_le (fun _ => hB ..))
    (P.pay_quarter X h) hφ lo hi).congr
  intro t
  rw [integral_integral_swap (hF t)]
  apply integral_congr_ae
  exact .of_forall fun z => int_map
    ((P.at_mp (z.1 - (t+x))).prod (P.at_mp (z.1 + shift q - (t+y))))
    (fun a => P.payoff X h a z.2.1 (rot φ z.2).1)
    (Measurable.aestronglyMeasurable (by fun_prop))

end Palette

end OAI.NumberTheory.RankCircuits.Window
