module

public import OAI.NumberTheory.Langlands.LevelScalar
public import OAI.NumberTheory.Langlands.Base.Regular
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.HorizonPNT
import OAI.NumberTheory.Langlands.RatAPI
import OAI.NumberTheory.Langlands.WeightSum
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.CanSpecGood
import OAI.NumberTheory.Langlands.PrimeSummable

/-!
# Validity of the all-prime scalar motion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open MeasureTheory.Langlands

open ArithmeticIntersections Set _root_.MeasureTheory

local notation "K" => (⊥ : LField)

private lemma bot_weight (w : Place K) : w.weight = 1 := by
  let v := w.restrict (algebraMap ℚ K)
  have h := v.sum_weight_over (algebraMap ℚ K)
  have eq : v.over (algebraMap ℚ K) = {w} := by
    ext u
    rw [Finset.mem_singleton, Place.mem_over]
    exact ⟨fun e => injective_restrict_bot e, by rintro rfl; rfl⟩
  rwa [Place.weight_rat, eq, Finset.sum_singleton] at h

variable (B : Base) [B.Regular] [B.R.Ambient] [B.R.IsDense]

lemma prime_valid : B.P.Valid where
  weight {p} _ := by
    let w : Place K := .finite (botPrime p)
    exact (Base.Regular.weight K w).trans (bot_weight w)
  coprime {p q} _ _ ne := by
    apply Base.Regular.coprime
    exact fun h => ne (botPrime_injective (Place.finite.inj h))
  spec _ := Arith.Place.canSpec_good _

lemma scalar_valid : B.P.scalarMotion.Valid where
  places := prime_valid B
  sparse := by
    change IsSparse univᶜ
    rw [compl_univ]
    exact isSparse_of_finite finite_empty
  continuous _ := continuous_const
  measurable _ := measurable_const

lemma scalar_horizon [PNT.PrimeTheorem] : B.P.scalarMotion.Horizon := by
  let m := B.P.scalarMotion
  have eq (p) : m.measure p = haarProb Unit := by
    rw [m.measure_of_mem (show p ∈ m.retained from mem_univ _)]
    have prob : IsProbabilityMeasure (m.law p) := by
      rw [m.law_eq_map p ((scalar_valid B).measurable p).aemeasurable]
      exact (Measure.isProbabilityMeasure_map_iff
          ((scalar_valid B).measurable p).aemeasurable).mpr inferInstance
    ext s
    by_cases h : () ∈ s
    · rw [show s = univ from eq_univ_of_forall (fun _ => h), measure_univ, measure_univ]
    · rw [show s = ∅ from eq_empty_of_forall_notMem (fun _ => h), measure_empty, measure_empty]
  change HorizonLaw m.measure
  rw [funext eq]
  exact horizonLaw_haarProb Unit

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
