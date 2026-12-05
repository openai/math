module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! A scalar bootstrap bounds the action and the integral of the distance to the regular orbit in terms of the charge and cutoff errors. -/

namespace OAI

set_option autoImplicit false

@[expose] public noncomputable section

namespace Yamabe.Localization.Energy.Bootstrap

/-- Integrals of the cutoff, Laplacian, transition error, energy and self-dual curvature terms. -/
structure IntegralTerms where
  mass : ℝ
  heat : ℝ
  transitionError : ℝ
  action : ℝ
  loss : ℝ
  clamp : ℝ
  transition : ℝ
  sdB : ℝ
  sdH : ℝ

namespace IntegralTerms

instance : Add IntegralTerms where
  add a b :=
    ⟨a.mass + b.mass, a.heat + b.heat, a.transitionError + b.transitionError, a.action + b.action,
      a.loss + b.loss, a.clamp + b.clamp, a.transition + b.transition, a.sdB + b.sdB, a.sdH + b.sdH⟩

structure IntegratedBounds (a : IntegralTerms) (P δ : ℝ) : Prop where
  transitionError : 0 ≤ a.transitionError
  action : 0 ≤ a.action
  loss : 0 ≤ a.loss
  clamp : 0 ≤ a.clamp
  b : (a.action + a.loss) / P + a.sdB ≤
    a.mass + a.heat + P * (a.transitionError + δ * a.clamp + a.transition)
  h : a.sdH ≤ 2 * a.mass + P * (a.action + a.clamp + a.transitionError)

structure OrbitEstimates (a : IntegralTerms) (Q ε e : ℝ) : Prop where
  linear : a.transition ≤ Q * a.clamp
  quadratic : a.transition ≤ Q * (e / ε) * (a.clamp + a.action) ^ 2
  hardy : a.loss + a.action + a.transitionError ≤ ε / Q →
    a.clamp ≤ Q * (a.loss + a.action + a.transitionError)

structure VanishingCutoffTerms (a : IntegralTerms) : Prop where
  mass : a.mass = 0
  transitionError : a.transitionError = 0
  clamp : a.clamp = 0
  transition : a.transition = 0

variable {a b : IntegralTerms}
variable {P Q H V η ε e δ z : ℝ}

theorem IntegratedBounds.add (ha : a.IntegratedBounds P δ) (hb : b.IntegratedBounds P δ) :
    (a + b).IntegratedBounds P δ := by
  refine ⟨add_nonneg ha.transitionError hb.transitionError, add_nonneg ha.action hb.action,
    add_nonneg ha.loss hb.loss, add_nonneg ha.clamp hb.clamp, ?_, ?_⟩
  · change ((a.action + b.action) + (a.loss + b.loss)) / P + (a.sdB + b.sdB) ≤
      (a.mass + b.mass) + (a.heat + b.heat) +
      P * ((a.transitionError + b.transitionError) + δ * (a.clamp + b.clamp) + (a.transition + b.transition))
    linear_combination ha.b + hb.b
  · change a.sdH + b.sdH ≤ 2 * (a.mass + b.mass) +
      P * ((a.action + b.action) + (a.clamp + b.clamp) + (a.transitionError + b.transitionError))
    linear_combination ha.h + hb.h

theorem OrbitEstimates.add_clean (ha : a.OrbitEstimates Q ε e) (hb : b.VanishingCutoffTerms)
    (sa : a.IntegratedBounds P δ) (sb : b.IntegratedBounds P δ)
    (hQ : 0 ≤ Q) (hε : 0 ≤ ε) (he : 0 ≤ e) : (a + b).OrbitEstimates Q ε e := by
  have hact : a.action ≤ (a + b).action := le_add_of_nonneg_right sb.action
  have hc : (a + b).clamp = a.clamp := by
    change a.clamp + b.clamp = _
    rw [hb.clamp, add_zero]
  have hr : (a + b).transition = a.transition := by
    change a.transition + b.transition = _
    rw [hb.transition, add_zero]
  constructor
  · rw [hr, hc]
    exact ha.linear
  · rw [hr, hc]
    refine ha.quadratic.trans ?_
    have := add_nonneg sa.clamp sa.action
    gcongr
  · have hl : a.loss ≤ (a + b).loss := le_add_of_nonneg_right sb.loss
    have hd : a.transitionError ≤ (a + b).transitionError := le_add_of_nonneg_right sb.transitionError
    intro h
    rw [hc]
    exact (ha.hardy ((add_le_add (add_le_add hl hact) hd).trans h)).trans
      (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hl hact) hd) hQ)

/-- Excess SD energy B (sum of CW surplus and ASD). -/
def excessB (a : IntegralTerms) (V : ℝ) : ℝ := a.sdB - V

/-- Excess SD energy H (sum of CW surplus and ASD). -/
def excessH (a : IntegralTerms) (V : ℝ) : ℝ := a.sdH - 2 * V

private def primary (a : IntegralTerms) (V : ℝ) : ℝ :=
  a.loss + a.action + a.transitionError + a.excessB V

/--
Scalar hypotheses. Use z = ε normally; the sharp exact-case result
comes by applying again with z = 0 using a guard already proved.
-/
structure Conditions (a : IntegralTerms) (V P Q H η ε e δ z : ℝ) : Prop where
  spliced : a.IntegratedBounds P δ
  orbits : a.OrbitEstimates Q ε e
  eps_pos : 0 < ε
  slack_nonneg : 0 ≤ e
  slack_le : e ≤ η
  delta_le : δ ≤ η
  z_nonneg : 0 ≤ z
  z_le : z ≤ ε
  mass_le : a.mass ≤ V + η * z
  transitionError_le : a.transitionError ≤ η * z
  excessB : 0 ≤ a.excessB V
  excessH : 0 ≤ a.excessH V
  heat_le : a.heat ≤ η * (a.excessB V + a.excessH V)
  guarded : a.clamp ≤ ε ∨
    (a.transition = 0 ∧ δ ≤ η * z ∧ a.clamp ≤ H ∧ a.heat ≤ 0)

/-- Small-energy conclusions. -/
structure SmallEnergyEstimates (a : IntegralTerms) (V z : ℝ) : Prop where
  action : a.action ≤ z
  clamp : a.clamp ≤ z / 2
  excess : a.excessB V + a.excessH V ≤ z

/-- η suffices for the bootstrap. -/
def BootstrapEstimate (P Q H η : ℝ) : Prop :=
  ∀ {a : IntegralTerms} {V ε e δ z : ℝ}, a.Conditions V P Q H η ε e δ z → a.SmallEnergyEstimates V z

end IntegralTerms
end Yamabe.Localization.Energy.Bootstrap
end

noncomputable section

namespace Yamabe.Localization.Energy.Bootstrap.IntegralTerms

open Filter Topology

variable {a : IntegralTerms}
variable {V P Q H η ε e δ z : ℝ}

/-! ### Linear estimate for ramp error -/

private theorem transition_interp (h : a.Conditions V P Q H η ε e δ z)
    (hQ : 0 ≤ Q) (hg : a.clamp ≤ ε) :
    a.transition ≤ Q * Real.sqrt η * (a.clamp + a.action) := by
  have hε := h.eps_pos
  have hη := h.slack_nonneg.trans h.slack_le
  have hca := add_nonneg h.spliced.clamp h.spliced.action
  have htarget : 0 ≤ Q * Real.sqrt η * (a.clamp + a.action) := by positivity
  rcases le_total a.transition 0 with hr | hr
  · exact hr.trans htarget
  apply le_of_sq_le_sq _ htarget
  calc
    a.transition ^ 2 = a.transition * a.transition := sq _
    _ ≤ (Q * ε) * (Q * (e / ε) * (a.clamp + a.action) ^ 2) :=
      mul_le_mul (h.orbits.linear.trans (mul_le_mul_of_nonneg_left hg hQ))
        h.orbits.quadratic hr (by positivity)
    _ = (Q ^ 2 * (e / ε * ε)) * (a.clamp + a.action) ^ 2 := by ring
    _ ≤ (Q ^ 2 * η) * (a.clamp + a.action) ^ 2 := by
      rw [div_mul_cancel₀ _ hε.ne']
      gcongr
      exact h.slack_le
    _ = (Q * Real.sqrt η * (a.clamp + a.action)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hη]

/-! ### Bounds for the sum of two sets of energy integrals -/

private theorem action_le_primary (h : a.Conditions V P Q H η ε e δ z) :
    a.action ≤ a.primary V := by
  unfold primary
  linear_combination h.spliced.loss + h.spliced.transitionError + h.excessB

private theorem excessB_le_primary (h : a.Conditions V P Q H η ε e δ z) :
    a.excessB V ≤ a.primary V := by
  unfold primary
  linear_combination h.spliced.action + h.spliced.loss + h.spliced.transitionError

private theorem primary_bound (h : a.Conditions V P Q H η ε e δ z)
    (hP : 1 ≤ P) :
    a.primary V ≤
      η * z + P * (η * z + a.heat + P * (a.transitionError + δ * a.clamp + a.transition)) := by
  have ppos : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hex := h.excessB
  unfold primary excessB at *
  have heq := div_mul_cancel₀ (a.action + a.loss) ppos.ne'
  linear_combination P * h.spliced.b + P * h.mass_le + h.transitionError_le +
    (a.sdB - V) * hP - heq

private theorem secondary_bound (h : a.Conditions V P Q H η ε e δ z)
    (hP : 0 ≤ P) :
    a.excessH V ≤ 2 * (η * z) + P * (a.primary V + a.clamp) := by
  unfold primary excessH
  linear_combination h.spliced.h + 2 * h.mass_le + P * h.excessB + P * h.spliced.loss

private theorem error_est (h : a.Conditions V P Q H η ε e δ z)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hH : 1 ≤ H)
    {T : ℝ} (hz : z ≤ T) (hx : a.primary V ≤ T)
    (hg : a.clamp ≤ ε → a.clamp ≤ T) :
    a.heat ≤ η * (1 + 2 * η + 2 * P) * T ∧
    δ * a.clamp ≤ η * H * T ∧
    a.transition ≤ (2 * Q * Real.sqrt η) * T := by
  have hη := h.slack_nonneg.trans h.slack_le
  have hT := h.z_nonneg.trans hz
  have hc := h.spliced.clamp
  rcases h.guarded with hguard | ⟨hr, hδ, hcH, heat⟩
  · have hcT := hg hguard
    refine ⟨h.heat_le.trans ?_, ?_, (transition_interp h hQ hguard).trans ?_⟩
    · rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hη
      have hB := (excessB_le_primary h).trans hx
      linear_combination hB + secondary_bound h hP +
        2 * η * hz + P * hx + P * hcT
    · linear_combination a.clamp * h.delta_le + η * hcT + η * T * hH
    · have haT := (action_le_primary h).trans hx
      linear_combination Q * Real.sqrt η * hcT + Q * Real.sqrt η * haT
  · refine ⟨heat.trans (by positivity), ?_, by rw [hr]; positivity⟩
    have hδ' := hδ.trans (mul_le_mul_of_nonneg_left hz hη)
    calc
      _ ≤ η * T * H := mul_le_mul hδ' hcH hc (by positivity)
      _ = _ := by ring

/-- Primary coefficient. Continuous in η and zero at η = 0. -/
private def coeff (P Q H η : ℝ) : ℝ :=
  η + P * (η + η * (1 + 2 * η + 2 * P) +
    P * (η + η * H + 2 * Q * Real.sqrt η))

private theorem envelope (h : a.Conditions V P Q H η ε e δ z)
    (hP : 1 ≤ P) (hQ : 0 ≤ Q) (hH : 1 ≤ H)
    {T : ℝ} (hz : z ≤ T) (hx : a.primary V ≤ T)
    (hg : a.clamp ≤ ε → a.clamp ≤ T) :
    a.primary V ≤ coeff P Q H η * T := by
  have p0 : 0 ≤ P := zero_le_one.trans hP
  obtain ⟨hheat, hδ, hr⟩ := error_est h p0 hQ hH hz hx hg
  have hz' := mul_le_mul_of_nonneg_left hz (h.slack_nonneg.trans h.slack_le)
  apply (primary_bound h hP).trans
  unfold coeff
  linear_combination hz' + P * hz' + P * hheat +
    P ^ 2 * (h.transitionError_le + hz' + hδ + hr)

/-! ### Absorption and the sign Hardy estimate -/

private theorem squeeze_once {x c w t : ℝ}
    (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hcw : w * c < 1) (hx : x ≤ c * max t (w * x)) :
    x ≤ c * t := by
  rcases le_total (w * x) t with h | h
  · exact hx.trans_eq (by rw [max_eq_left h])
  · rw [max_eq_right h] at hx
    have h0 : x ≤ 0 := by
      by_contra! hpos
      have := mul_lt_mul_of_pos_right hcw hpos
      exact (not_lt_of_ge hx) (by linear_combination this)
    exact h0.trans (by positivity)

private theorem absorb (h : a.Conditions V P Q H η ε e δ z)
    (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hH : 1 ≤ H)
    (hc : 0 ≤ coeff P Q H η) (hsmall : Q * coeff P Q H η < 1) :
    a.primary V ≤ coeff P Q H η * z ∧ a.clamp ≤ Q * a.primary V := by
  have hq : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  have hx0 : 0 ≤ a.primary V := h.excessB.trans (excessB_le_primary h)
  have hxq : a.primary V ≤ Q * a.primary V := by
    linear_combination a.primary V * hQ
  -- First envelope at the guard threshold.
  have first : a.primary V ≤ coeff P Q H η * ε :=
    squeeze_once hc h.eps_pos.le hsmall
      (envelope h hP hq.le hH (h.z_le.trans (le_max_left _ _))
        (hxq.trans (le_max_right _ _))
        (fun hg => hg.trans (le_max_left _ _)))
  -- This qualifies for propagating the clamp via the orbit inequality.
  have first' : a.primary V ≤ ε / Q := by
    apply (le_div_iff₀ hq).mpr
    have hε := h.eps_pos.le
    linear_combination Q * first + ε * hsmall.le
  have hl : a.loss + a.action + a.transitionError ≤ a.primary V :=
    le_add_of_nonneg_right h.excessB
  have improved := (h.orbits.hardy (hl.trans first')).trans
    (mul_le_mul_of_nonneg_left hl hq.le)
  -- Second envelope, sharp even when z = 0.
  exact ⟨squeeze_once hc h.z_nonneg hsmall
    (envelope h hP hq.le hH (le_max_left _ _) (hxq.trans (le_max_right _ _))
      (fun _ => improved.trans (le_max_right _ _))), improved⟩

private theorem works_of_small (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hH : 1 ≤ H)
    (hc₁ : coeff P Q H η < 1)
    (hc₂ : Q * coeff P Q H η < 1 / 2)
    (hc₃ : 2 * η + (1 + P + P * Q) * coeff P Q H η < 1) :
    BootstrapEstimate P Q H η := by
  intro a V ε e δ z h
  have p := zero_le_one.trans hP
  have q := zero_le_one.trans hQ
  have r := zero_le_one.trans hH
  have hη := h.slack_nonneg.trans h.slack_le
  have hc : 0 ≤ coeff P Q H η := by unfold coeff; positivity
  obtain ⟨hx, hg⟩ := absorb h hP hQ hH hc (hc₂.trans (by norm_num))
  have hz := h.z_nonneg
  refine ⟨(action_le_primary h).trans ?_, hg.trans ?_, ?_⟩
  · linear_combination hx + z * hc₁.le
  · linear_combination Q * hx + z * hc₂.le
  · linear_combination excessB_le_primary h + secondary_bound h p +
      P * hg + (1 + P + P * Q) * hx + z * hc₃.le

public theorem eventually_works (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hH : 1 ≤ H) :
    ∀ᶠ η in 𝓝 (0 : ℝ), BootstrapEstimate P Q H η := by
  have hc : Continuous (coeff P Q H) := by unfold coeff; fun_prop
  have hc₂ := continuous_const (y := Q) |>.mul hc
  have hc₃ : Continuous fun η => 2 * η + (1 + P + P * Q) * coeff P Q H η :=
    (continuous_const.mul continuous_id').add (continuous_const.mul hc)
  have h0 : coeff P Q H 0 = 0 := by simp [coeff]
  have h₁ : ∀ᶠ η in 𝓝 (0 : ℝ), coeff P Q H η < 1 :=
    hc.continuousAt.eventually (gt_mem_nhds (by simp [h0]))
  have h₂ : ∀ᶠ η in 𝓝 (0 : ℝ), Q * coeff P Q H η < 1 / 2 :=
    hc₂.continuousAt.eventually (gt_mem_nhds (by norm_num [h0]))
  have h₃ : ∀ᶠ η in 𝓝 (0 : ℝ), 2 * η + (1 + P + P * Q) * coeff P Q H η < 1 :=
    hc₃.continuousAt.eventually (gt_mem_nhds (by simp [h0]))
  filter_upwards [h₁, h₂, h₃] using fun _ => works_of_small hP hQ hH

end Yamabe.Localization.Energy.Bootstrap.IntegralTerms

end

end OAI
