module

public import OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.PhaseCost
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Disk

/-!
# Boundary principle for query price
-/

@[expose] public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel

open StateSpace Circuit CAT
open scoped unitInterval NNReal Alphabet

namespace MatrixAction

open Metric MeasureTheory

variable {A : StateSpace} {k C₀ : ℝ} (T : MatrixAction A k C₀)
  {X : Type} [Alphabet X] {Y : Type} [Alphabet Y]

theorem pay_rim {p : ℂ → A X} (hp : WHolo p (closedBall 0 1))
    (hs : ∀ (z : Circle) (Q : Type) [Alphabet Q] [Fintype Q] [DecidableEq Q],
      Soft (Q := Q × Fin 2) (T.bill (p z) 1))
    {f : ℂ → X → ℂ}
    (hc : ∀ a, ContinuousOn (fun z => f z a) (closedBall 0 1))
    (hd : ∀ a, DifferentiableOn ℂ (fun z => f z a) (ball 0 1))
    {z : ℂ} (hz : z ∈ closedBall 0 1) :
    ∃ t : Circle, T.pay (p z) (f z) ≤ T.pay (p t) (f t) + 1 := by
  rcases disk_cases hz with h | ⟨t,rfl⟩
  swap; · exact ⟨t,le_add_of_nonneg_right zero_le_one⟩
  by_contra! low
  apply not_le_of_gt (sub_one_lt (T.pay (p z) (f z)))
  refine T.pay_le ?_
  intro Q _ _ _ w hw
  have h₁ := (discMove.analytic h).continuousOn
  have h₂ := (discMove.analytic h).differentiableOn.mono ball_subset_closedBall
  have h₃ := discMove.maps_closedBall h
  let u : C(Circle, A X) := ⟨fun t => p (discMove z t),
    (hp.continuousOn.comp h₁ h₃).comp_continuous continuous_subtype_val
      (fun t => sphere_subset_closedBall t.property)⟩
  obtain ⟨hcont,hfee⟩ := T.fee_holo 1 w u (fun t => hs (discMove.circle z h t) Q)
    (fun t => f (discMove z t)) (fun a => (hc a).comp h₁ h₃)
    (fun a => (hd a).comp h₂ (discMove.maps_ball h))
  rw [hp.center _ ⟨h₁,h₂⟩ h₃ u (fun _ => rfl), discMove.at_zero] at hfee
  refine hfee.trans ?_
  set B := T.pay (p z) (f z) - 1
  have hw' := fun t : Circle => (T.fee_le_pay _ _ hw).trans
    (show _ ≤ B from le_sub_iff_add_le.mpr (low (discMove.circle z h t)).le)
  exact (integral_mono (loop_integrable hcont) (integrable_const B) hw').trans_eq (by simp)

end MatrixAction

end OAI.NumberTheory.Transcendence.Schanuel
