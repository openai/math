module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Wide
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Chord
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Blend
import OAI.NumberTheory.Langlands.PrimeBasic

/-! Recover fore from local mixture. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Multiplicative
open scoped Classical NNReal ENNReal

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky

open MeasureTheory.Langlands
open TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
  {C : Type} [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
  [CompactSpace C] [T2Space C] [SecondCountableTopology C]
  {l : Label K C} {D : Ports C}
  {E : (TimeGroup K → ℝ) → ℝ≥0∞}
  {m : D.Place → ProbabilityMeasure (ℤ → K)}

private lemma above_weighs {p} (hp : p ∉ D.omitted) : Weighs (D.above p) D.wt :=
  ⟨fun v _ => D.nonneg v,D.total p hp⟩

private lemma mix_eq (q : Quarters) (hp : q.1 ∉ D.omitted) :
    mix D m q = blend (D.above q.1) D.wt (fun v => (m v).toMeasure.map (pairMap q.2)) := by
  rw [mix, ite_eq_right hp, blend]

lemma Wide.marginals (h : Wide l D E m) (q : Quarters) :
    (mix D m q).map Prod.fst = haarProb K ∧ (mix D m q).map Prod.snd = haarProb K := by
  by_cases hp : q.1 ∈ D.omitted
  · simp [mix, hp, Measure.map_fst_prod, Measure.map_snd_prod]
  rw [mix_eq _ hp]
  refine ⟨(above_weighs hp).map measurable_fst ?_, (above_weighs hp).map measurable_snd ?_⟩
  · intro v _
    rw [Measure.map_map measurable_fst (pairMap_cont _).measurable]
    exact (h.plays v).marginal 0
  · intro v _
    rw [Measure.map_map measurable_snd (pairMap_cont _).measurable]
    exact (h.plays v).marginal q.2

private def chime (D : Ports C) (m : D.Place → ProbabilityMeasure (ℤ → K))
    (U V : Profile K) (q : Quarters) :=
  D.omittedᶜ.indicator (fun _ => primeWeight q) q.1 *
    ∫ x, ∫ p, chord (primeTime q) U V p x ∂(mix D m q)

private lemma chime_zero {U V : Profile K} {q : Quarters}
    (hx : radius U + radius V < primeTime q) : chime D m U V q = 0 := by
  have eq p x : chord (primeTime q) U V p x = 0 := by
    by_contra h
    linarith [(abs_le.mp (bound_chord h).1).1,(abs_le.mp (bound_chord h).2).2]
  simp [chime,eq]

private lemma chime_eq (U V : Profile K) (p : Nat.Primes) (j : ℕ+) :
    chime D m U V (p,j) = ∑ v ∈ D.above p, D.wt v * echo (D.e v) j (m v) U V := by
  by_cases hp : p ∈ D.omitted
  · have ha : D.above p = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv =>
      D.good v (((D.mem ..).mp hv).symm ▸ hp)
    simp [chime,hp,ha]
  have : IsProbabilityMeasure (mix D m (p,j)) := by
    rw [mix_eq _ hp]
    exact (above_weighs hp).prob fun _ _ =>
      (Measure.isProbabilityMeasure_map_iff (pairMap_cont _).measurable.aemeasurable).mpr inferInstance
  rw [chime, Set.indicator_of_mem (Set.mem_compl hp),
    ← integral_integral_swap (chord_integrable measurable_id' (mix D m (p,j))), mix_eq _ hp]
  change primeWeight _ * (∫ p, tone _ U V p ∂_) = _
  rw [(above_weighs hp).integral, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun v hv => ?_
    rw [mul_left_comm,
      integral_map (pairMap_cont _).measurable.aemeasurable
        (tone_integrable measurable_id' _).aestronglyMeasurable,
      ← (D.mem ..).mp hv]
    rfl
  · exact fun _ _ => tone_integrable measurable_id' _

private lemma fore_eq (U V : Profile K) :
    fore D.omitted (mix D m) U V =
      U.profile.mass * V.profile.moment - ∑' q, chime D m U V q := by
  have eq (z) : Real.exp z.1.toAdd * V.profile z =
      V z * Real.exp (z.1.toAdd/2) := by
    rw [Profile.profile_apply, ← mul_assoc, ← Real.exp_add, mul_comm]
    ring_nf
  rw [fore, Profile.moment, Profile.mass]
  simp_rw [eq, Profile.profile_apply]
  simp only [mul_comm (U _) (Real.exp _)]
  rfl

lemma exists_fare (D : Ports C) (m : D.Place → ProbabilityMeasure (ℤ → K))
    (U V : Profile K) :
    ∃ (S : Finset D.Place) (J : Finset ℕ+),
      fore D.omitted (mix D m) U V + fore D.omitted (mix D m) V U =
        rebate U.profile V.profile - ∑ v ∈ S, D.wt v * fare (D.e v) J (m v) U V := by
  let b := finite_primeTime_le (radius U + radius V)
  let P := b.toFinset.image Prod.fst
  let J := b.toFinset.image Prod.snd
  have hx q (hq : q ∉ P ×ˢ J) : radius U + radius V < primeTime q := by
    by_contra! hw
    have h := b.mem_toFinset.mpr hw
    exact hq (Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ h, Finset.mem_image_of_mem _ h⟩)
  refine ⟨P.biUnion D.above,J, ?_⟩
  rw [fore_eq, fore_eq,
    tsum_eq_sum (fun q hq => chime_zero (hx q hq)),
    tsum_eq_sum (s := P ×ˢ J) (fun q hq => chime_zero (by rw [add_comm]; exact hx q hq)),
    sub_add_sub_comm, rebate, ← Finset.sum_add_distrib, Finset.sum_product,
    Finset.sum_biUnion]
  · congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [chime_eq, ← Finset.sum_add_distrib, ← mul_add]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [fare, Finset.mul_sum]
  · exact fun p _ q _ h => Finset.disjoint_left.mpr fun _ hp hq =>
      h (((D.mem ..).mp hp).symm.trans ((D.mem ..).mp hq))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
