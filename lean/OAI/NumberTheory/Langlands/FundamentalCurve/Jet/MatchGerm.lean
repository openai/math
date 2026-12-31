module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.MotionAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ReturnGerm.GermBasic
import OAI.NumberTheory.Langlands.Horizon

/-!
# Matching on germs from duration estimates
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith Filter Topology TimeGroup

variable {R : Arith} {P : PrimePlaces R}
variable {C : R.Bundle} {b ε : ℝ}

private theorem directed [TangentAPI] {γ : ReturnGerm P} (hb : 0 < b) (X Y : ℝ → C.Cut)
    (h : ∀ᶠ i in γ.filter, let p := i.2.1
      (P.spec p).Good ∧
      i.2.evaluation.winDist (P.spec p) C (b * deltaPrime p) (X i.1) (Y i.1) ≤ ε) :
    γ.directed C b X Y ≤ b * ε := by
  unfold ReturnGerm.directed
  have bound {f : PIndex P → ℝ} (hf : ∀ᶠ i in γ.filter, f i ∈ Set.Icc 0 (b * ε)) :
      γ.lim f ≤ b * ε :=
    (isClosed_Icc.mem_of_tendsto (γ.tendsto_lim_of_compact isCompact_Icc hf) hf).2
  apply bound
  filter_upwards [h] with i hi
  have : (P.spec i.2.1).Good := hi.1
  have a := i.2.evaluation.winGap_nonneg (P.spec i.2.1) C
      (b * deltaPrime i.2.1) (X i.1) (Y i.1)
  have a' := (i.2.evaluation.winGap_le_winDist ..).trans hi.2
  rw [Place.Eval.winGap,mul_comm b,div_mul_eq_div_div,← mul_comm b] at a a'
  rw [le_div_iff₀ hb,zero_mul] at a
  exact ⟨a,(div_le_iff₀' hb).mp a'⟩

variable {G : Type} [Group G]

private theorem bound (p : Nat.Primes) (g : G) (z : TimeGroup G) {c : ℝ} (h : b ≤ c * scale z) :
    b * deltaPrime p ≤ c * logPrime p * min (scale z) (scale (z * pitch p g ^ (-1:ℤ))) := by
  have big : (1:ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.pos
  have eq : scale (pitch p g) = (p : ℕ) := Real.exp_log (by linarith)
  rw [zpow_neg_one,scale_mul,scale_inv,eq,min_eq_right
    (mul_le_of_le_one_right (scale_pos z).le (inv_le_one_of_one_le₀ big))]
  exact (mul_le_mul_of_nonneg_right h (deltaPrime_pos p).le).trans_eq
    (by unfold deltaPrime; ring)

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

public theorem HasEstimate.matching [TangentAPI] {M : PrimeMotion P G} {Y : TimeGroup G → C.Cut}
    (hv : P.ValidOn M.retained) (h : HasEstimate M C Y) (hy : Continuous Y)
    (right : ∀ z z' w, dist (Y (z*w)) (Y (z'*w)) = dist (Y z) (Y z')) :
    M.sample.Matching C Y := by
  intro ε pos
  obtain ⟨c,hc,est⟩ := h (ε/2/2) (by positivity)
  refine ⟨c,hc, fun z γ sel b hb le => ?_⟩
  let w := z * (γ.theta M.sample)⁻¹
  have near := Metric.tendsto_nhds.mp ((hy.tendsto w).comp
    (tendsto_const_nhds.mul (γ.tendsto_theta M.sample).inv)) (ε/2/2) (by positivity)
  have step : ∀ᶠ i in γ.filter, (P.spec i.2.1).Good ∧
      i.2.evaluation.winDist (P.spec i.2.1) C (b * deltaPrime i.2.1)
        (Y z) (Y (w * tauBack i.1)) ≤ ε/2 := by
    filter_upwards [near,(M.selected_sample γ).mp sel] with i hi hp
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
      exact est _ hp _ z _ (mul_pos hb (deltaPrime_pos _)) (bound _ _ _ le)
    · rw [right]
      exact hi.le
  unfold ReturnGerm.distance
  let X₀ : ℝ → C.Cut := fun _ => Y z
  let X₁ := fun n => Y (w * tauBack n)
  refine (add_le_add (directed hb X₀ X₁ step) (directed (ε := ε/2) hb X₁ X₀ ?_)).trans_eq ?_
  · filter_upwards [step] with i hi
    exact ⟨hi.1, le_trans (Place.Eval.winDist_comm ..).le hi.2⟩
  · rw [← mul_add,add_halves]

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
