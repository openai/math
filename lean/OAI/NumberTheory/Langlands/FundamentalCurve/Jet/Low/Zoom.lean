module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfile
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Cross
public import OAI.NumberTheory.Langlands.TimeGroup.Scale
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore

/-!
# Zooming box depths at one label
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low

open ArithmeticIntersections Filter Topology TimeGroup

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [CompactSpace G]
variable {L : ℝ}


theorem zoom (i : Box L) (p : Nat.Primes) (z : TimeGroup G) (s r : ℝ)
    (h : r < (s - i.age * logPrime p)*scale z) :
    ∃ j : Box L, (∀ᶠ x in 𝓝 z, i.profile x ≤ j.profile x) ∧
      r ≤ j.lowerDepth p s ∧ r ≤ - j.upperDepth p (-s) := by
  let t := z.1.toAdd
  have hL := i.band.len_pos.trans_le i.band.len_le
  obtain ⟨lo,hi,⟨a,b⟩,e,k⟩ := exists_Icc_mem_subset_of_mem_nhds (a := t) (inter_mem
    (show {x | r < (s-i.age * logPrime p)*Real.exp x} ∈ 𝓝 t from
      (isOpen_lt continuous_const (continuous_const.mul Real.continuous_exp)).mem_nhds h)
    (Ioo_mem_nhds (show t-L/2 < t by linarith) (show t < t+L/2 by linarith)))
  have q : t ∈ Set.Ioo lo hi := by rwa [← interior_Icc, mem_interior_iff_mem_nhds]
  have d := a.trans b
  obtain ⟨h1,e1,_⟩ := k (Set.left_mem_Icc.mpr d)
  obtain ⟨h2,_,e2⟩ := k (Set.right_mem_Icc.mpr d)
  let j := i.withBand ⟨lo,hi,q.1.trans q.2, by linarith⟩
  refine ⟨j, ?_, h1.le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le),
    h2.le.trans ?_⟩

  · have c : Continuous (fun x : TimeGroup G => x.1.toAdd) := continuous_fst
    filter_upwards [(c.tendsto z) (Ioc_mem_nhds q.1 q.2)] with x hx
    rw [Box.profile_apply, Box.profile_apply, ite_eq_left (show _ ∈ j.band.region from hx)]
    split
    · exact le_refl i.age
    · exact j.pos.le
  · change _ ≤ -((-s + i.age * logPrime p)*Real.exp hi)
    exact le_of_eq (by ring)

variable {a b : Profile G}

theorem zoom_eq (i j : Box L) (ab : a ≤ b) (fit : b ≤ i.profile)
    (cover : Function.support (b - a) ⊆ {x | i.profile x ≤ j.profile x}) :
    a ⊔ (b ⊓ j.profile) = b := by
  apply le_antisymm (sup_le ab inf_le_left)
  intro x
  rw [Profile.sup_apply, Profile.inf_apply]
  rcases le_or_gt (b x) (a x) with h|h
  · exact h.trans le_sup_left
  refine le_sup_of_le_right (le_inf le_rfl ((fit x).trans (cover ?_)))
  rw [Function.mem_support, Profile.sub_apply]
  exact ne_of_gt ((sub_pos.mpr h).trans_le le_sup_left)

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low
