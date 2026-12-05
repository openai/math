module

public import OAI.Yamabe.Localization.BootstrapConstants
import Mathlib.Tactic.LinearCombination

namespace OAI

/-!
# Applying the scalar bootstrap with charge accounting
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

noncomputable section

namespace Yamabe.Localization.Energy.Bootstrap

open Manifolds Monopole Clutching
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped Yamabe.NormedInstances

namespace ChargeTerms

variable {A C ε e t w : ℝ} {s : BootstrapConstants A C}
variable {a b : ChargeTerms}

/-! ### CW balance -/

private theorem Balance.add (ha : a.Balance) (hb : b.Balance) : (a + b).Balance := by
  refine ⟨add_nonneg ha.asd hb.asd, ?_, add_le_add ha.b hb.b, ?_⟩
  · change ∑ i, (a.cw i + b.cw i) =
      a.sdB + b.sdB + (a.sdH + b.sdH) - (a.asd + b.asd)
    rw [Finset.sum_add_distrib, ha.total, hb.total]; ring
  · change (∑ i, (a.cw i + b.cw i)) - (a.cw (some 1) + b.cw (some 1)) ≤ a.sdH + b.sdH
    rw [Finset.sum_add_distrib]
    linear_combination ha.h + hb.h

private theorem sum_target : (∑ i, target i) = -3 := by
  norm_num [Fintype.sum_option, Fin.sum_univ_succ]

private theorem surplus_b (a : ChargeTerms) : a.surplus (some 1) = a.cw (some 1) - volumeTarget := by
  rw [surplus, target_some]; ring

private theorem sum_surplus (a : ChargeTerms) :
    (∑ i, a.surplus i) = (∑ i, a.cw i) - 3 * volumeTarget := by
  simp only [surplus, Finset.sum_add_distrib, ← Finset.mul_sum, sum_target]
  ring

public theorem bootstrap (h : a.Contribution s t) (hsmall : Energy.Small s.η ε e t)
    (horbit : a.OrbitEstimates s.Q ε e)
    (hw : 0 ≤ w) (hw' : w ≤ ε)
    (hcaps : a.MassAndErrorBounds s.η w)
    (hg : a.clamp ≤ ε ∨
      (a.transition = 0 ∧ Real.exp (-t) ≤ s.η * w ∧ a.clamp ≤ s.H ∧ a.heat ≤ 0))
    (hs : ∀ i, 0 ≤ a.surplus i)
    (hf : a.heat ≤ s.η * ∑ i, a.surplus i) :
    a.SmallIntegrals w ∧ (∑ i, a.surplus i) ≤ w := by
  have hn := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hs i)
  have hB : 0 ≤ a.excessB volumeTarget := by
    have := hs (some 1)
    rw [surplus_b] at this
    exact this.trans (sub_le_sub_right h.balance.b _)
  have hH : 0 ≤ a.excessH volumeTarget := by
    have hsH : a.surplus (some 1) ≤ (∑ i, a.surplus i) :=
      Finset.single_le_sum (fun i _ => hs i) (Finset.mem_univ _)
    rw [surplus_b, sum_surplus] at hsH
    unfold IntegralTerms.excessH
    linear_combination hsH + h.balance.h
  have heq :
      a.excessB volumeTarget + a.excessH volumeTarget =
        a.asd + (∑ i, a.surplus i) := by
    rw [IntegralTerms.excessB, IntegralTerms.excessH, sum_surplus, h.balance.total]; ring
  have hs' : (∑ i, a.surplus i) ≤ a.excessB volumeTarget + a.excessH volumeTarget :=
    heq.symm ▸ le_add_of_nonneg_left h.balance.asd
  have hheat := hf.trans (mul_le_mul_of_nonneg_left hs' s.pos.le)
  have hcond : a.Conditions volumeTarget s.P s.Q s.H s.η ε e (Real.exp (-t)) w :=
    ⟨h.spliced, horbit, hsmall.scale.1, hsmall.slack.1, hsmall.slack.2,
      hsmall.smoothing, hw, hw', hcaps.mass, hcaps.transitionError, hB, hH, hheat, hg⟩
  have sharp := s.works hcond
  refine ⟨⟨sharp.action, sharp.clamp, ?_⟩, hs'.trans sharp.excess⟩
  exact (le_add_of_nonneg_right hn).trans (heq ▸ sharp.excess)

/-! ### Two pieces: auxiliary has vanishing mass, guard, ramp and dirt -/

public theorem pair (ha : a.Contribution s t) (hb : b.Contribution s t)
    (hsmall : Energy.Small s.η ε e t)
    (horbit : a.OrbitEstimates s.Q ε e) (hcaps : a.MassAndErrorBounds s.η ε)
    (hclean : b.VanishingCutoffTerms)
    (hg : a.clamp ≤ ε)
    (hs : ∀ i, 0 ≤ (a + b).surplus i)
    (hf : a.heat + b.heat ≤ s.η * ∑ i, (a + b).surplus i) :
    a.SmallIntegrals ε ∧ b.SmallIntegrals ε ∧ (∑ i, (a + b).surplus i) ≤ ε := by
  have h : (a + b).Contribution s t :=
    ⟨ha.spliced.add hb.spliced, ha.balance.add hb.balance⟩
  have hε := hsmall.scale.1.le
  have horb := horbit.add_clean hclean ha.spliced hb.spliced
    (zero_le_one.trans s.hQ) hε hsmall.slack.1
  have caps : (a + b).MassAndErrorBounds s.η ε := by
    constructor
    · change a.mass + b.mass ≤ _
      rw [hclean.mass, add_zero]; exact hcaps.mass
    · change a.transitionError + b.transitionError ≤ _
      rw [hclean.transitionError, add_zero]; exact hcaps.transitionError
  have hg' : (a + b).clamp ≤ ε := by
    change a.clamp + b.clamp ≤ _
    rw [hclean.clamp, add_zero]; exact hg
  obtain ⟨tiny, total⟩ := bootstrap h hsmall horb hε le_rfl caps (.inl hg') hs hf
  exact
    ⟨⟨(le_add_of_nonneg_right hb.spliced.action).trans tiny.action,
        (le_add_of_nonneg_right hb.spliced.clamp).trans tiny.clamp,
        (le_add_of_nonneg_right hb.balance.asd).trans tiny.asd⟩,
      ⟨(le_add_of_nonneg_left ha.spliced.action).trans tiny.action,
        (le_add_of_nonneg_left ha.spliced.clamp).trans tiny.clamp,
        (le_add_of_nonneg_left ha.balance.asd).trans tiny.asd⟩,
      total⟩

end ChargeTerms
end Yamabe.Localization.Energy.Bootstrap

end

end OAI
