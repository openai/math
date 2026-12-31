module

public import OAI.NumberTheory.Langlands.ContactMarginal
public import OAI.NumberTheory.Langlands.TimeGroup.Arch
public import OAI.NumberTheory.Langlands.FinPlace.Prime

import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Positive marginals of projected contacts
-/

public section

namespace OAI.NumberTheory.Langlands

open Langlands

open _root_.MeasureTheory Langlands.TimeGroup Set

namespace PlacePt

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    (x : PlacePt K)
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] (π : K →ₜ* G)

theorem restricted_marginalOn {U : Set G} (hU : MeasurableSet U) :
    ((x.contact.restrict {z | π z.2 ∈ U}).map (fun z => z.1.toAdd)).restrict (Ioi 0) =
    (((x.contactOn π).restrict (Prod.snd ⁻¹' U)).map (fun z => z.1.toAdd)).restrict (Ioi 0) := by
  ext s hs
  have hs' := hs.inter (measurableSet_Ioi (a := (0:ℝ)))
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs,
      Measure.map_apply continuous_fst.toAdd.measurable hs',
      Measure.map_apply continuous_fst.toAdd.measurable hs',
      Measure.restrict_apply (continuous_fst.toAdd.measurable hs'),
      Measure.restrict_apply (continuous_fst.toAdd.measurable hs'),
      contactOn, mapOffOne_apply (f := TimeGroup.map π) (by fun_prop)
        ((continuous_fst.toAdd.measurable hs').inter (measurable_snd hU))
        (fun h => lt_irrefl (0:ℝ) h.1.2)]
  rfl

theorem positive_marginalOn :
    (x.contact.map (fun z => z.1.toAdd)).restrict (Ioi 0) =
    ((x.contactOn π).map (fun z => z.1.toAdd)).restrict (Ioi 0) := by
  simpa using x.restricted_marginalOn π MeasurableSet.univ

theorem plus_part [DiscreteTopology G] {c} (hc : c ≠ 1)
    (hx : x.contactOn π = archLambda c) :
    ∃ H : OpenSubgroup K,
      ((x.contact.restrict {z | z.2 ∈ H}).map (fun z => z.1.toAdd)).restrict (Ioi 0) =
        plusMarginal := by
  refine ⟨⟨π.toMonoidHom.ker, (isOpen_discrete {1}).preimage π.continuous⟩, ?_⟩
  refine (x.restricted_marginalOn π (measurableSet_singleton 1)).trans ?_
  ext s hs
  have hs' := hs.inter (measurableSet_Ioi (a := (0:ℝ)))
  have hm := (continuous_fst.toAdd.measurable hs').inter
    (measurable_snd (measurableSet_singleton (1:G)))
  rw [hx, Measure.restrict_apply hs, Measure.map_apply continuous_fst.toAdd.measurable hs',
    Measure.restrict_apply (continuous_fst.toAdd.measurable hs'),
    archLambda, Measure.add_apply, Measure.map_apply (by fun_prop) hm,
    Measure.map_apply (by fun_prop) hm]
  change plusMeasure ((s ∩ Ioi 0) ∩ {t | (1:G) = 1}) +
    minusMeasure ((s ∩ Ioi 0) ∩ {t | c = 1}) = _
  simp only [hc, ofPred_false, ofPred_true, inter_univ, inter_empty, measure_empty, add_zero]
  rw [plusMeasure, withDensity_apply _ hs', plusMarginal, withDensity_apply _ hs,
    Measure.restrict_restrict hs]
  apply setLIntegral_congr_fun hs'
  intro t ht
  dsimp [plusDensity]
  rw [abs_of_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht.2)))]

end PlacePt

namespace TimeGroup

theorem archLambda_positive {G : Type} [One G] [MeasurableSpace G] (c : G) :
    ((archLambda c).map (fun z => z.1.toAdd)).restrict (Ioi 0) =
      positiveMarginal 0 := by
  have hm : Measurable (fun z : TimeGroup G => z.1.toAdd) :=
    (show Measurable (fun t : Multiplicative ℝ => t.toAdd) from by fun_prop).comp measurable_fst
  rw [archLambda, Measure.map_add _ _ hm, Measure.map_map hm (by fun_prop), Measure.map_map hm (by fun_prop)]
  change (plusMeasure.map id + minusMeasure.map id).restrict _ = _
  rw [Measure.map_id, Measure.map_id, positiveMarginal_zero]
  ext s hs
  have hs' := hs.inter (measurableSet_Ioi (a := (0:ℝ)))
  rw [Measure.restrict_apply hs, Measure.add_apply, plusMeasure, minusMeasure,
    withDensity_apply _ hs', withDensity_apply _ hs',
    Measure.restrict_apply hs, withDensity_apply _ hs',
    ← lintegral_add_left (by unfold plusDensity; fun_prop)]
  apply setLIntegral_congr_fun hs'
  intro t ht
  dsimp [plusDensity, minusDensity]
  have he : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht.2))
  rw [abs_of_pos he, ← ENNReal.ofReal_add (by positivity) (by positivity),
    show -2*t = -t + -t by ring, Real.exp_add,
    show 1 - Real.exp (-t) * Real.exp (-t) = (1 - Real.exp (-t)) * (1 + Real.exp (-t)) by ring]
  congr 1
  field_simp
  ring

end TimeGroup

namespace FinPlace

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  (v : FinPlace K)

theorem primeLambda_positive_aux
    (hn : ∀ j g, 0 ≤ v.pitchWeight j g)
    (hsum : ∀ j : ℤ, 0 < j → ∑ g, v.pitchWeight j g = logPrime v.p) :
    (v.primeLambda.map (fun z => z.1.toAdd)).restrict (Ioi 0) =
      positiveMarginal (logPrime v.p) := by
  have hp := logPrime_pos v.p
  ext s hs
  have hs' := hs.inter (measurableSet_Ioi (a := (0:ℝ)))
  have hm : Measurable (fun z : TimeGroup Gal(K/ℚ) => z.1.toAdd) := continuous_fst.toAdd.measurable
  rw [Measure.restrict_apply hs, Measure.map_apply hm hs', primeLambda,
    Measure.sum_apply _ (hm hs'), positiveMarginal_pos hp,
    Measure.restrict_apply hs, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hs',
    grid_pos hp, ← iUnion_singleton_eq_range, inter_iUnion, measure_iUnion,
    ← ENNReal.tsum_mul_left]
  · refine tsum_congr fun j => ?_
    rw [Measure.finsetSum_apply]
    simp_rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (hm hs')]
    by_cases hj : j * logPrime v.p ∈ s ∩ Ioi 0
    · rw [inter_singleton_of_mem hj, Measure.count_singleton, mul_one]
      have hj' : 0 < j := by exact_mod_cast (pos_of_mul_pos_left hj.2 hp.le)
      refine Eq.trans ?_ (congrArg ENNReal.ofReal (hsum j hj'))
      rw [ENNReal.ofReal_sum_of_nonneg (fun g _ => hn j g)]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [indicator_of_mem, Pi.one_apply, mul_one]
      exact hj
    · rw [inter_singleton_of_notMem hj, measure_empty, mul_zero]
      refine Finset.sum_eq_zero fun _ _ => ?_
      rw [indicator_of_notMem, mul_zero]
      exact hj
  · intro i j hne
    apply disjoint_left.mpr
    rintro _ ⟨-,rfl⟩ ⟨-,he⟩
    apply hne
    exact_mod_cast mul_right_cancel₀ hp.ne' he
  · exact fun _ => hs'.inter (measurableSet_singleton _)

end FinPlace
end OAI.NumberTheory.Langlands
