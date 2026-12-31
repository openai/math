module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.MotionAPI

import all OAI.NumberTheory.Langlands.FundamentalCurve.Jet.MatchGerm

/-!
# Germ matching via uniform pitch estimates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith Filter Topology TimeGroup

variable {R : Arith} {P : PrimePlaces R}
variable {G : Type} [Group G]
variable {C : R.Bundle} {M : PrimeMotion P G} {Y : TimeGroup G → C.Cut}

def CofEstimate (M : PrimeMotion P G) (C : R.Bundle) (Y : TimeGroup G → C.Cut) : Prop :=
  ∃ S ∈ cofinite, ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ p ∈ S, ∀ e, TestEstimate C Y P ε c p e (M.h p e)

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- Variant of MatchGerm for right-uniform actions rather than isometric. -/
theorem CofEstimate.matching [TangentAPI]
    (hv : P.ValidOn M.retained) (h : CofEstimate M C Y)
    (right : ∀ w, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ w' in 𝓝 w, ∀ n, dist (Y (w' * tauBack n)) (Y (w * tauBack n)) ≤ ε) :
    M.sample.Matching C Y := by
  obtain ⟨S,hS,h⟩ := h
  intro ε pos
  obtain ⟨c,hc,est⟩ := h (ε/2/2) (by positivity)
  refine ⟨c,hc, fun z γ sel b hb le => ?_⟩
  let w := z * (γ.theta M.sample)⁻¹
  have near := (tendsto_const_nhds.mul (γ.tendsto_theta M.sample).inv).eventually
    (right w (ε/2/2) (by positivity))
  have step : ∀ᶠ i in γ.filter, (P.spec i.2.1).Good ∧
      i.2.evaluation.winDist (P.spec i.2.1) C (b * deltaPrime i.2.1)
        (Y z) (Y (w * tauBack i.1)) ≤ ε/2 := by
    filter_upwards [near,(M.selected_sample γ).mp sel,γ.tendsto_prime hS] with i hi hp hm
    have := hv.spec hp
    refine ⟨this,(i.2.evaluation.winDist_triangle _ _ _ _
      (Y (z * (M.sample.theta i)⁻¹ * tauBack i.1)) _).trans ?_⟩
    refine (add_le_add ?_ ((i.2.evaluation.winDist_bound ..).trans ?_)).trans_eq (add_halves _)
    · have eq : (M.sample.theta i)⁻¹ * tauBack i.1 =
          pitch i.2.1 (M.h i.2.1 i.2.2) ^ (-1:ℤ) := by
        apply Prod.ext
        · simp [Sample.theta,pTime,pitch]
          rw [div_eq_mul_inv,mul_right_comm,mul_inv_cancel,one_mul]
        · simp [Sample.theta,pitch]
      rw [mul_assoc,eq]
      exact est _ hm _ z _ (mul_pos hb (deltaPrime_pos _)) (bound _ _ _ le)
    · exact hi _
  unfold ReturnGerm.distance
  let X₀ : ℝ → C.Cut := fun _ => Y z
  let X₁ := fun n => Y (w * tauBack n)
  refine (add_le_add (directed hb X₀ X₁ step) (directed (ε := ε/2) hb X₁ X₀ ?_)).trans_eq ?_
  · filter_upwards [step] with i hi
    exact ⟨hi.1, le_trans (Place.Eval.winDist_comm ..).le hi.2⟩
  · rw [← mul_add,add_halves]

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
