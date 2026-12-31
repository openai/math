module

public import OAI.NumberTheory.Langlands.Profile.Conv
public import OAI.NumberTheory.Langlands.Profile.Zoom

import OAI.NumberTheory.Langlands.Profile.Translate

/-!
# Reward for staying in the residual profile

Pure profile lemma for the passage from the stripwise inequality
to visibility.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Profile

open TimeGroup Function _root_.MeasureTheory Set Filter
open scoped Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [SecondCountableTopology G]

def rebate (T J : Profile G) := T.check.convolve J

def bonus (T J A : Profile G) := (rebate T J).convolve A.check 1

lemma bonus_eq (T J A : Profile G) :
    bonus T J A = ∫ u, rebate T J u * A u ∂kappa G := by
  simp [bonus,convolve_apply]

lemma bonus_add (T J A B : Profile G) :
    bonus T J (A+B) = bonus T J A + bonus T J B := by
  have h : (A+B).check = A.check + B.check := rfl
  unfold bonus
  rw [h,convolve_add,add_apply]

lemma rebate_eq (T J : Profile G) (u) :
    rebate T J u = ∫ y, (T.right u) y * J y ∂kappa G := by
  simp [rebate, convolve_apply']

lemma bonus_assoc (T J A : Profile G) :
    bonus T J A = ∫ y, T y * J.convolve A.check y ∂kappa G := by
  simp [bonus,rebate,convolve_assoc,convolve_apply']

omit [SecondCountableTopology G] in
private lemma product_integrable (f g : Profile G) :
    Integrable (fun u => f u * g u) (kappa G) :=
  (f.isSignal.mul g.isSignal).integrable

/-- Average rebate on an increment can be bounded locally. -/
lemma bonus_le (T J A : Profile G) {c : ℝ}
    (h : ∀ u ∈ support A, rebate T J u ≤ c) : bonus T J A ≤ c * A.mass := by
  rw [bonus_eq,mass,← integral_const_mul]
  apply integral_mono (product_integrable _ _) (A.integrable.const_mul c)
  intro u
  change rebate T J u * A u ≤ _
  by_cases hu : A u = 0
  · simp [hu]
  · exact mul_le_mul_of_nonneg_right (h u hu) (A.nonneg u)

/-- The bonus is nearly full on the whole residual tranche, uniformly
over thin band profiles supported near z, and is paid for locally by
actual intersection masses. -/
theorem exists_bonus (D : Profile G) (z : TimeGroup G) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ V ∈ 𝓝 z, ∃ J : Profile G, ∀ T : Profile G,
      support T ⊆ V → (∀ u, T u ≤ δ) →
      (D.mass - ε) * T.mass ≤ bonus T J D ∧
      ∀ u, rebate T J u ≤ (T.right u ⊓ D.zoom z).mass := by
  let F := D.zoom z
  let w : ℕ → ℝ := fun n => 1 / (n+1 : ℝ)
  let S (n) := {x | w n ≤ F x}
  have pos n : 0 < w n := by dsimp [w]; positivity
  have ms n : MeasurableSet (S n) := measurableSet_le measurable_const F.measurable
  have cs n : IsCompact (closure (S n)) :=
    F.hasCompactSupport.of_isClosed_subset isClosed_closure (closure_mono fun _ h =>
      ((pos n).trans_le h).ne')
  let J n := strip (ms n) (cs n) 1
  have J_eq n x : J n x = (S n).indicator (fun _ => 1) x := rfl
  let L := D.left z
  have C : Tendsto (fun n => (J n).convolve D.check z) atTop (𝓝 D.mass) := by
    rw [← mass_left D z,mass]
    have e n : (J n).convolve D.check z = ∫ u, J n u * L u ∂kappa G := by
      simp [convolve_apply,L]
    simp only [e]
    refine tendsto_integral_of_dominated_convergence L
      (fun _ => (product_integrable ..).aestronglyMeasurable) L.integrable
      (fun n => .of_forall fun x => ?_) (.of_forall fun x => ?_)
    · rw [J_eq,indicator]
      split
      · simp [abs_of_nonneg (L.nonneg_apply x)]
      · simp
    · change Tendsto _ _ (𝓝 (L x))
      apply tendsto_const_nhds.congr'
      rcases (L.nonneg_apply x).eq_or_lt with h|h
      · exact .of_forall fun n => by simp only [← h,mul_zero]
      · have hx : 0 < F x := by
          rw [show F = D.zoom z from rfl,zoom_apply]
          exact div_pos h (scale_pos z)
        filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
          (gt_mem_nhds hx)] with n hn
        have hm : x ∈ S n := hn.le
        rw [J_eq,indicator_of_mem hm,one_mul]
  obtain ⟨n,hn⟩ := (C.eventually (lt_mem_nhds (sub_lt_self _ hε))).exists
  let V := {y | D.mass - ε < (J n).convolve D.check y}
  have HV : V ∈ 𝓝 z := (continuous_convolve ..).continuousAt (lt_mem_nhds hn)
  refine ⟨_,pos n,V,HV,J n,fun T hT hw => ⟨?_, fun u => ?_⟩⟩
  · rw [bonus_assoc,mul_comm]
    unfold mass
    rw [← integral_mul_const]
    apply integral_mono (T.integrable.mul_const _) (product_integrable ..)
    intro x
    change T x * (D.mass - ε) ≤ T x * _
    by_cases hx : T x = 0
    · simp [hx]
    · exact mul_le_mul_of_nonneg_left (le_of_lt (hT hx)) (T.nonneg x)
  · rw [rebate_eq,mass]
    apply integral_mono (product_integrable ..) (integrable _)
    intro y
    change T.right u y * J n y ≤ (T.right u ⊓ F) _
    by_cases hy : y ∈ S n
    · rw [J_eq,indicator_of_mem hy,mul_one,inf_apply]
      exact le_min le_rfl ((hw _).trans hy)
    · rw [J_eq,indicator_of_notMem hy,mul_zero]
      exact nonneg _ y

end OAI.NumberTheory.Langlands.Profile
