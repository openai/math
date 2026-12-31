module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.OverlapBasic
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Scale.Fit

/-!
# Positive weights and per-place overlap bounds

For an open pair (good meshes, positive trim factor), overlap weights
are positive whenever there are overlaps, and similarly for link weights.
Even on coarse meshes, a place's contribution at either vertex is capped
by the corresponding share times vertex mass. Thus overlaps supported
on an exceptional set of places can be paid for cheaply.
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Route

open Real Finset

variable {V L ι κ : Type*}

structure Open (P : Route V L) (Q : Meshed L ι) (U : Meshed L κ) : Prop extends P.Good where
  low : Q.Good
  high : U.Good
  factor : 0 < P.factor Q.toSide U.toSide

variable [Finite L] {P : Route V L}

section factor

variable {Q U : Side L}

lemma factor_upper (hp : P.Good) (hq : Q.Good) (hu : U.Good) : P.factor Q U ≤ 1 := by
  have z := div_pos (hq.lowOrd_pos hp.d_pos) (hu.highOrd_pos hp.H_pos)
  exact (mul_le_of_le_one_right (exp_pos _).le (sub_le_self _ z.le)).trans
    (exp_le_one_iff.mpr (neg_nonpos.mpr P.η_pos.le))

lemma factor_lower (hp : P.Good) (hq : Q.Good)
    (hw : Q.lowOrd P.d ≤ P.τ * P.H) (hu : P.High U) :
    1 - 3 * (P.R * P.τ) ≤ P.factor Q U := by
  let f := Q.lowOrd P.d / U.highOrd P.H
  have hf : 0 < f := div_pos (hq.lowOrd_pos hp.d_pos) (hu.highOrd_pos hp.H_pos)
  have hf' : f ≤ 2 * P.R * P.τ := hu.ratio hp.toValid hw
  have he : exp (-P.η) * f ≤ f := mul_le_of_le_one_left hf.le
    (exp_le_one_iff.mpr (neg_nonpos.mpr P.η_pos.le))
  have hy : P.η ≤ P.R * P.τ :=
    hp.η_le.trans (le_mul_of_one_le_left hp.τ_pos.le hp.one)
  change _ ≤ exp (-P.η) * (1 - f)
  linarith only [hf', he, hy, add_one_le_exp (-P.η)]

lemma factor_pos_of_ord (hp : P.Good) (hq : Q.Good)
    (hw : Q.lowOrd P.d ≤ P.τ * P.H) (hu : P.High U) : 0 < P.factor Q U :=
  lt_of_lt_of_le (by linarith only [hp.Rτ_tiny]) (factor_lower hp hq hw hu)

lemma factor_pos (hp : P.Good) (hq : P.Low Q) (hu : P.High U) : 0 < P.factor Q U :=
  factor_pos_of_ord hp hq.toGood (hq.ord hp.toValid) hu

end factor

variable {Q : Meshed L ι} {U : Meshed L κ} {v : V}

namespace Open

lemma of_fit (hp : P.Good) (hq : Q.Good) (hu : U.Good)
    (low : P.Low Q.toSide) (high : P.High U.toSide) : P.Open Q U :=
  ⟨hp, hq, hu, factor_pos hp low high⟩

variable (a : P.Open Q U)
include a

lemma factor_le : P.factor Q.toSide U.toSide ≤ 1 :=
  factor_upper a.toGood a.low.toGood a.high.toGood

lemma lowShare_pos (hv : v ∈ P.active) : 0 < P.lowShare Q.toSide U.toSide v :=
  mul_pos (mul_pos (div_pos a.factor a.high.horiz_pos)
    (mul_pos (a.logP_pos v hv) (exp_pos _))) (a.npos v)

lemma highShare_pos (s : ℝ) (hv : v ∈ P.active) : 0 < P.highShare Q.toSide U.toSide s v :=
  mul_pos (mul_pos (mul_pos (div_pos a.factor a.low.vert_pos) (exp_pos s))
    (a.logP_pos v hv)) (a.npos v)

lemma depth_pos (z : Q.Vert) (hv : v ∈ P.active) : 0 < P.depth Q U.toSide z v :=
  mul_pos (mul_pos (mul_pos a.factor (a.high.highOrd_pos a.H_pos)) (a.logP_pos v hv)) (exp_pos _)

lemma rate_pos (hv : v ∈ P.active) : 0 < P.rate Q.toSide U.toSide v :=
  mul_pos (div_pos (div_pos a.vol_pos a.low.pos.cost_pos) a.low.card_pos) (a.lowShare_pos hv)

lemma overlapPortion_pos {z : Q.Vert} {h : U.Vert} (b : P.Overlap Q U z h v) :
    0 < P.overlapPortion Q U z h v := by
  rw [b.portion_rate]
  exact mul_pos b.pos.cost_pos (a.rate_pos b.active)

lemma overlapPortion_nonneg (z : Q.Vert) (h : U.Vert) (v : V) :
    0 ≤ P.overlapPortion Q U z h v := by
  by_cases b : P.Overlap Q U z h v
  · exact (a.overlapPortion_pos b).le
  · rw [overlapPortion_zero b]

lemma portion_pos {z : Q.Vert} {h : U.Vert} (b : P.Link Q U z h v) :
    0 < P.portion Q U z h v := by
  rw [b.portion]
  exact mul_pos (a.low.lowMass_pos a.vol_pos z) (a.lowShare_pos b.active)

lemma portion_nonneg (z : Q.Vert) (h : U.Vert) (v : V) : 0 ≤ P.portion Q U z h v := by
  by_cases b : P.Link Q U z h v
  · exact (a.portion_pos b).le
  · rw [portion_zero b]

lemma portion_le_overlap (z : Q.Vert) (h : U.Vert) (v : V) :
    P.portion Q U z h v ≤ P.overlapPortion Q U z h v := by
  by_cases b : P.Link Q U z h v
  · rw [b.portion_rate, (b.overlap a.low).portion_rate, b.zone]
  · rw [portion_zero b]
    exact a.overlapPortion_nonneg ..

section
variable [Fintype V]

lemma weight_nonneg (z : Q.Vert) (h : U.Vert) : 0 ≤ P.weight Q U z h :=
  sum_nonneg fun _ _ => a.portion_nonneg ..

lemma overlapWeight_nonneg (z : Q.Vert) (h : U.Vert) : 0 ≤ P.overlapWeight Q U z h :=
  sum_nonneg fun _ _ => a.overlapPortion_nonneg ..

lemma weight_pos {z : Q.Vert} {h : U.Vert} :
    0 < P.weight Q U z h ↔ ∃ v, P.Link Q U z h v := by
  refine ⟨fun hw => exists_link_of_weight_ne hw.ne', ?_⟩
  rintro ⟨v, b⟩
  exact sum_pos' (fun _ _ => a.portion_nonneg ..) ⟨v, mem_univ v, a.portion_pos b⟩

lemma overlapWeight_pos {z : Q.Vert} {h : U.Vert} :
    0 < P.overlapWeight Q U z h ↔ ∃ v, P.Overlap Q U z h v := by
  refine ⟨fun hw => exists_overlap hw.ne', ?_⟩
  rintro ⟨v, b⟩
  exact sum_pos' (fun _ _ => a.overlapPortion_nonneg ..)
    ⟨v, mem_univ v, a.overlapPortion_pos b⟩

end

private lemma overlap_cap {A : Type*} (s : Finset A)
    (z : A → Q.Vert) (h : A → U.Vert) (hv : v ∈ P.active) {I : Seg} (hi : I.Pos)
    (hle : ∀ i, P.Overlap Q U (z i) (h i) v → P.zone Q U (z i) (h i) v ≤ I)
    (hu : ∀ i j, P.Overlap Q U (z i) (h i) v → P.Overlap Q U (z j) (h j) v →
      (P.zone Q U (z i) (h i) v).Hit (P.zone Q U (z j) (h j) v) → i = j) :
    ∑ i ∈ s, P.overlapPortion Q U (z i) (h i) v ≤ I.cost * P.rate Q.toSide U.toSide v := by
  classical
  let t := s.filter fun i => P.Overlap Q U (z i) (h i) v
  have g := (Seg.sum_increments exp_monotone hi t (fun i => P.zone Q U (z i) (h i) v)
    (fun i h => (mem_filter.mp h).2.pos)
    (fun i h => hle i (mem_filter.mp h).2)
    (fun i h j h' => hu i j (mem_filter.mp h).2 (mem_filter.mp h').2)).1
  rw [← sum_subset (show t ⊆ s from filter_subset ..)]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right g (a.rate_pos hv).le)
    rw [sum_mul]
    exact sum_le_sum fun _ hi => le_of_eq (mem_filter.mp hi).2.portion_rate
  · exact fun i hi ht => overlapPortion_zero fun b => ht (mem_filter.mpr ⟨hi, b⟩)

lemma overlap_low (z : Q.Vert) (s : Finset U.Vert) (hv : v ∈ P.active) :
    ∑ h ∈ s, P.overlapPortion Q U z h v ≤
      Q.lowMass P.vol z * P.lowShare Q.toSide U.toSide v := by
  have g : (Q.seg z).cost * P.rate Q.toSide U.toSide v =
      Q.lowMass P.vol z * P.lowShare Q.toSide U.toSide v := by
    rw [rate, Meshed.lowMass]; ring
  rw [← g]
  refine a.overlap_cap s (fun _ => z) id hv (a.low.seg_pos z)
    (fun _ _ => Seg.inter_le_left) ?_
  rintro i j bi bj ⟨_, hi, hj⟩
  exact a.high.unique ⟨_, (mem_zone.mp hi).2, (mem_zone.mp hj).2⟩
    (bi.label.symm.trans bj.label)

lemma overlap_high (h : U.Vert) (s : Finset Q.Vert) (hv : v ∈ P.active) :
    ∑ z ∈ s, P.overlapPortion Q U z h v ≤
      U.highMass P.vol h * P.highShare Q.toSide U.toSide (U.seg h).rep v := by
  rw [← cost_shift_mul_rate P _ a.high]
  refine a.overlap_cap s id (fun _ => h) hv ((a.high.seg_pos h).shift _)
    (fun _ _ => Seg.inter_le_right) ?_
  rintro i j bi bj ⟨_, hi, hj⟩
  exact a.low.unique ⟨_, (mem_zone.mp hi).1, (mem_zone.mp hj).1⟩
    ((P.frob v).injective (bi.label.trans bj.label.symm))

variable [Fintype V]

/-- If all overlaps on a row are supported at exceptional places,
pay just the corresponding shares. -/
lemma edge_set_low (z : Q.Vert) (s : Finset U.Vert) (t : Finset V)
    (ht : ∀ v ∈ t, v ∈ P.active)
    (hs : ∀ h ∈ s, ∀ v, P.Overlap Q U z h v → v ∈ t) :
    ∑ h ∈ s, P.overlapWeight Q U z h ≤
      Q.lowMass P.vol z * ∑ v ∈ t, P.lowShare Q.toSide U.toSide v := by
  unfold overlapWeight
  rw [sum_comm, ← sum_subset (subset_univ t), mul_sum]
  · exact sum_le_sum fun v hv => a.overlap_low z s (ht v hv)
  · exact fun v _ hv => sum_eq_zero fun h hh =>
      overlapPortion_zero fun b => hv (hs h hh v b)

lemma edge_set_high (h : U.Vert) (s : Finset Q.Vert) (t : Finset V)
    (ht : ∀ v ∈ t, v ∈ P.active)
    (hs : ∀ z ∈ s, ∀ v, P.Overlap Q U z h v → v ∈ t) :
    ∑ z ∈ s, P.overlapWeight Q U z h ≤
      U.highMass P.vol h * ∑ v ∈ t, P.highShare Q.toSide U.toSide (U.seg h).rep v := by
  unfold overlapWeight
  rw [sum_comm, ← sum_subset (subset_univ t), mul_sum]
  · exact sum_le_sum fun v hv => a.overlap_high h s (ht v hv)
  · exact fun v _ hv => sum_eq_zero fun z hz =>
      overlapPortion_zero fun b => hv (hs z hz v b)

end Open

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Route
