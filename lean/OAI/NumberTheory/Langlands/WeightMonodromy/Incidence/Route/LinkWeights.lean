module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Route.LinkGeometry

/-!
# Link weights

An exact change of variables for a high cell: the weights on its
predecessor sum up to the high mass times the share evaluated at
the representative. Consequently we can compute weight marginals
from prime stars in both directions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Route

open Real Finset

variable {V L ι κ : Type*}

/-- Weight per unit exponential mass in the low interval. -/
def rate (P : Route V L) (Q U : Side L) (v : V) : ℝ :=
  P.vol / Q.I.cost / Q.S.card * P.lowShare Q U v

variable {P : Route V L} {Q : Meshed L ι} {U : Meshed L κ}
variable {z : Q.Vert} {h : U.Vert} {v : V}

theorem Link.portion (a : P.Link Q U z h v) :
    P.portion Q U z h v = Q.lowMass P.vol z * P.lowShare Q.toSide U.toSide v :=
  ite_eq_left a

theorem Link.portion_rate (a : P.Link Q U z h v) :
    P.portion Q U z h v = (Q.seg z).cost * P.rate Q.toSide U.toSide v := by
  rw [a.portion, Meshed.lowMass, rate]
  ring

theorem Link.portion_depth [Finite L] (a : P.Link Q U z h v) (hq : Q.Good) :
    P.portion Q U z h v =
      Q.breadth (Q.lowOrd P.d) z * (P.n v * P.depth Q U.toSide z v) := by
  rw [a.portion, hq.lowMass_eq, hq.cost_eq, lowShare, depth,
    sub_eq_add_neg, exp_add, Side.highOrd]
  ring

theorem portion_zero (a : ¬ P.Link Q U z h v) : P.portion Q U z h v = 0 :=
  ite_eq_right a

theorem highShare_mul (P : Route V L) (Q U : Side L) (s : ℝ) (v : V) :
    P.d * P.highShare Q U s v =
      P.n v * (P.factor Q U * Q.lowOrd P.d * P.logP v * exp s) := by
  rw [highShare, Side.lowOrd]
  ring

theorem cost_shift_mul_rate (P : Route V L) (B : Side L) (hu : U.Good)
    (h : U.Vert) (v : V) :
    ((U.seg h).shift (P.logP v)).cost * P.rate B U.toSide v =
      U.highMass P.vol h * P.highShare B U.toSide (U.seg h).rep v := by
  rw [Seg.cost_shift, ← (hu.seg_pos h).rep_mul]
  let f := exp (P.logP v) * exp (-P.logP v)
  have hf : f = 1 := by unfold f; rw [← exp_add, add_neg_cancel, exp_zero]
  conv_rhs => rw [← mul_one (_ * _), ← hf]
  unfold f rate lowShare highShare Meshed.highMass Side.horiz Side.vert Side.density
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem Link.sum_portion [Fintype κ] (a : P.Link Q U z h v)
    (hq : Q.Good) (hu : U.Good) :
    ∑ j, P.portion Q U z j v = Q.lowMass P.vol z * P.lowShare Q.toSide U.toSide v := by
  rw [sum_eq_single_of_mem h (mem_univ _), a.portion]
  exact fun _ _ hj => portion_zero fun b => hj (b.unique a hq hu)

/-- Weights of all links from a place into a high vertex. -/
theorem Pred.sum_portion [Fintype ι] (a : P.Pred Q.toSide U h v)
    (hq : Q.Good) (hu : U.Good) (cut : P.LowCut Q U) :
    ∑ z, P.portion Q U z h v =
      U.highMass P.vol h * P.highShare Q.toSide U.toSide (U.seg h).rep v := by
  classical
  have hc := (a.partition hq cut).sum_cost ((hu.seg_pos _).shift _)
  rw [← P.cost_shift_mul_rate _ hu, ← hc, sum_mul]
  let t := ({z | P.Link Q U z h v} : Finset Q.Vert)
  calc
    _ = ∑ z ∈ t, P.portion Q U z h v :=
      (sum_subset (subset_univ _) fun z hz hm =>
        portion_zero (fun b => hm (mem_filter.mpr ⟨hz, b⟩))).symm
    _ = _ := by
      rw [sum_subtype t (p := fun z => P.Link Q U z h v)
        (fun z => mem_filter.trans (and_iff_right (mem_univ z)))]
      exact sum_congr rfl fun z _ => z.property.portion_rate

private theorem test_sum {α : Type*} [Fintype α] [Fintype V]
    (w : α → V → ℝ) (s : Finset V) (m : ℝ) (share : V → ℝ)
    (hs : ∀ v ∈ s, ∑ j, w j v = m * share v)
    (hn : ∀ v ∉ s, ∑ j, w j v = 0)
    (f : α → ℝ) (g : V → ℝ) (h : ∀ j v, w j v ≠ 0 → f j = g v) :
    ∑ j, (∑ v, w j v) * f j = m * ∑ v ∈ s, share v * g v := by
  simp_rw [sum_mul]
  rw [sum_comm, mul_sum]
  calc
    _ = ∑ v, (∑ j, w j v) * g v := by
      refine sum_congr rfl fun v _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun j _ => ?_
      by_cases hw : w j v = 0
      · rw [hw, zero_mul, zero_mul]
      · rw [h j v hw]
    _ = ∑ v ∈ s, (∑ j, w j v) * g v :=
      (sum_subset (subset_univ _) fun v _ hv => by rw [hn v hv, zero_mul]).symm
    _ = _ := sum_congr rfl fun v hv => by rw [hs v hv, mul_assoc]

theorem link_of_portion_ne (a : P.portion Q U z h v ≠ 0) : P.Link Q U z h v :=
  of_not_not fun b => a (portion_zero b)

variable [Fintype V]

theorem exists_link_of_weight_ne (a : P.weight Q U z h ≠ 0) :
    ∃ v, P.Link Q U z h v :=
  of_not_not fun b => a (sum_eq_zero fun v _ => portion_zero fun c => b ⟨v, c⟩)

section low

variable [Fintype κ] {s : ℝ}

theorem LowCut.test (cut : P.LowCut Q U) (hq : Q.Good) (hu : U.Good)
    (hs : s ∈ Q.seg z) (f : U.Vert → ℝ) (g : V → ℝ)
    (he : ∀ h v, P.Link Q U z h v → f h = g v) :
    ∑ h, P.weight Q U z h * f h =
      Q.lowMass P.vol z * ∑ v ∈ P.lowStar U.toSide s (Q.label z),
        P.lowShare Q.toSide U.toSide v * g v := by
  apply test_sum
  · intro v hv
    obtain ⟨h, hh⟩ := (cut.mem_lowStar_iff hu hs).mp hv
    exact hh.sum_portion hq hu
  · intro v hv
    exact sum_eq_zero fun _ _ => portion_zero fun a => hv (a.mem_lowStar hu hs)
  · exact fun _ _ h => he _ _ (link_of_portion_ne h)

theorem LowCut.sum_weight (cut : P.LowCut Q U) (hq : Q.Good) (hu : U.Good)
    (hs : s ∈ Q.seg z) :
    ∑ h, P.weight Q U z h =
      Q.lowMass P.vol z * ∑ v ∈ P.lowStar U.toSide s (Q.label z),
        P.lowShare Q.toSide U.toSide v := by
  simpa only [mul_one] using cut.test hq hu hs (fun _ => 1) (fun _ => 1) (fun _ _ _ => rfl)

theorem LowRain.sum_weight {δ : ℝ} (rain : P.LowRain Q.toSide U.toSide δ)
    (hp : 0 < P.vol) (hq : Q.Good) (hu : U.Good) (cut : P.LowCut Q U) (z : Q.Vert) :
    |(∑ h, P.weight Q U z h) - Q.lowMass P.vol z| ≤ Q.lowMass P.vol z * δ := by
  have hs := (hq.seg_pos z).lo_mem
  have hm := hq.lowMass_pos hp z
  rw [cut.sum_weight hq hu hs, ← mul_sub_one, abs_mul, abs_of_pos hm]
  exact mul_le_mul_of_nonneg_left (rain _ (Seg.mem_mono (hq.seg_le _) hs) _) hm.le

end low

section high

variable [Fintype ι]

theorem HighCut.test (back : P.HighCut Q.toSide U)
    (hq : Q.Good) (hu : U.Good) (cut : P.LowCut Q U)
    (h : U.Vert) (f : Q.Vert → ℝ) (g : V → ℝ)
    (he : ∀ z v, P.Link Q U z h v → f z = g v) :
    ∑ z, P.weight Q U z h * f z =
      U.highMass P.vol h * ∑ v ∈ P.highStar Q.toSide (U.seg h).rep (U.label h),
        P.highShare Q.toSide U.toSide (U.seg h).rep v * g v := by
  have hs := (hu.seg_pos h).rep_mem
  apply test_sum (fun z => P.portion Q U z h)
  · intro v hv
    exact ((back.mem_highStar_iff hs).mp hv).sum_portion hq hu cut
  · intro v hv
    exact sum_eq_zero fun _ _ => portion_zero fun a =>
      hv ((a.pred hq back).mem_highStar hs)
  · exact fun _ _ h => he _ _ (link_of_portion_ne h)

theorem HighCut.sum_weight (back : P.HighCut Q.toSide U)
    (hq : Q.Good) (hu : U.Good) (cut : P.LowCut Q U) (h : U.Vert) :
    ∑ z, P.weight Q U z h =
      U.highMass P.vol h * ∑ v ∈ P.highStar Q.toSide (U.seg h).rep (U.label h),
        P.highShare Q.toSide U.toSide (U.seg h).rep v := by
  simpa only [mul_one] using
    back.test hq hu cut h (fun _ => 1) (fun _ => 1) (fun _ _ _ => rfl)

theorem HighRain.sum_weight {δ : ℝ} (rain : P.HighRain Q.toSide U.toSide δ)
    (hp : 0 < P.vol) (hq : Q.Good) (hu : U.Good)
    (cut : P.LowCut Q U) (back : P.HighCut Q.toSide U) (h : U.Vert) :
    |(∑ z, P.weight Q U z h) - U.highMass P.vol h| ≤ U.highMass P.vol h * δ := by
  have hm := hu.highMass_pos hp h
  rw [back.sum_weight hq hu cut, ← mul_sub_one, abs_mul, abs_of_pos hm]
  exact mul_le_mul_of_nonneg_left
    (rain _ (Seg.mem_mono (hu.seg_le _) (hu.seg_pos h).rep_mem) _) hm.le

end high

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Route
