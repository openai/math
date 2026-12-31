module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.FreqSub
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Pole
public import OAI.NumberTheory.Langlands.TimeMultLemmas
import OAI.NumberTheory.Langlands.URep.Class.Terms
import OAI.NumberTheory.Langlands.UOpsInduction
import OAI.NumberTheory.Langlands.UOpsCharacter
import OAI.NumberTheory.Langlands.UOpsOps

/-!
# Additivity of spectral terms

Frequency measures and pole terms for a general unitary coefficient are
those for irreducibles extended additively. `combine` uses the compact
frequencies, translating them according to mode: subtract the mode's
second coordinate (mode is the left type with time character of
*negative* exponent).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wave

open Analysis.Langlands

open _root_.MeasureTheory

variable {K : Type*} [Group K] [TopologicalSpace K]

section Aggregate

variable (Z : UDual K → Measure ℝ)

/-- Additive extension. -/
def aggregate (X : URep.Class K) : Measure ℝ :=
  Measure.sum fun ρ => X.mult ρ • Z ρ

lemma aggregate_zero : aggregate Z 0 = 0 := by
  simp [aggregate]

lemma aggregate_add (X Y : URep.Class K) :
    aggregate Z (X + Y) = aggregate Z X + aggregate Z Y := by
  simp only [aggregate, URep.Class.mult_add, add_smul, Measure.sum_add_sum]

lemma aggregate_val (ρ : UDual K) : aggregate Z ρ.val = Z ρ := by
  classical
  ext s hs
  rw [aggregate, Measure.sum_apply _ hs, tsum_eq_single ρ]
  · rw [URep.Class.mult_val_self, one_smul]
  · intro σ hσ
    rw [URep.Class.mult_val, ite_eq_right hσ.symm, zero_smul, Measure.coe_zero, Pi.zero_apply]

end Aggregate

section Combine

variable (Z : UDual K → Measure ℝ)

/-- Shift for an irreducible time-group type. -/
def modeShift (τ : UDual (TimeGroup K)) : Measure ℝ :=
  let m := (TimeMode.equivUDual K).symm τ
  (Z m.1).map (· - m.2)

lemma modeShift_irred (m : TimeMode K) :
    modeShift Z m.irred = (Z m.1).map (· - m.2) := by
  simp only [modeShift, TimeMode.symm_irred]

lemma combine_eq_aggregate : combine Z = aggregate (modeShift Z) := by
  funext X
  rw [combine, aggregate, ← Measure.sum_comp_equiv (TimeMode.equivUDual K)]
  simp only [Function.comp_def, TimeMode.equivUDual_apply, TimeMode.irred_homDim, modeShift_irred]

lemma combine_zero : combine Z 0 = 0 := by
  rw [combine_eq_aggregate, aggregate_zero]

lemma combine_add (X Y : URep.Class (TimeGroup K)) :
    combine Z (X + Y) = combine Z X + combine Z Y := by
  rw [combine_eq_aggregate, aggregate_add]

lemma combine_irred (m : TimeMode K) :
    combine Z m.irred.val = (Z m.1).map (· - m.2) := by
  rw [combine_eq_aggregate, aggregate_val, modeShift_irred]

lemma combine_comp_snd (X : URep.Class K) :
    combine Z (X.comp (.snd _ _)) = aggregate Z X := by
  induction X using URep.Class.induction with
  | zero => simp [combine_zero, aggregate_zero]
  | step ρ X h =>
    have hρ : ρ.val.comp (.snd _ _) = (TimeMode.irred (ρ, 0)).val := by
      apply URep.Class.char_injective
      funext z
      rw [URep.Class.char_comp]
      change ρ.char z.2 = (TimeMode.irred (ρ, 0)).char z
      erw [TimeMode.irred_char, TimeMode.char_apply]
      simp only [neg_zero, timeChar_zero_apply, one_mul]
    erw [URep.Class.comp_add, combine_add, aggregate_add, hρ, h, combine_irred, aggregate_val]
    simp only [sub_zero, Measure.map_id']

end Combine

section Pole

variable (X Y : URep.Class (TimeGroup K)) (h : ℝ → ℂ)

lemma poleTerm_zero : poleTerm (0 : URep.Class (TimeGroup K)) h = 0 := by
  simp [poleTerm]

lemma poleTerm_add : poleTerm (X + Y) h = poleTerm X h + poleTerm Y h := by
  let v t := laplace h (1 / 2 + Complex.I * t) + laplace h (-1 / 2 + Complex.I * t)
  have hs (X : URep.Class (TimeGroup K)) : Summable (fun t => X.timeMult t * v t) :=
    summable_of_hasFiniteSupport
      (X.finite_timeMult_support.subset (fun t ht h0 => ht (by simp [h0])))
  unfold poleTerm
  simp only [URep.Class.timeMult_add, Nat.cast_add, add_mul]
  exact (hs X).tsum_add (hs Y)

open scoped Classical in
lemma poleTerm_irred (m : TimeMode K) :
    poleTerm m.irred.val h =
    if m.1 = 1 then
      laplace h (1 / 2 + Complex.I * (-m.2 : ℝ)) +
      laplace h (-1 / 2 + Complex.I * (-m.2 : ℝ))
    else 0 := by
  classical
  rw [poleTerm, tsum_eq_single (-m.2)]
  · rw [URep.Class.timeMult_irred]
    by_cases he : m.1 = 1 <;> simp [he]
  · intro t ht
    simp [URep.Class.timeMult_irred, ht]

end Pole

section Frequencies

variable [MeasurableSpace K] [Wave K]

lemma freqTime_zero : freqTime (0 : URep.Class (TimeGroup K)) = 0 :=
  combine_zero _

lemma freqTime_add (X Y : URep.Class (TimeGroup K)) :
    freqTime (X + Y) = freqTime X + freqTime Y :=
  combine_add _ _ _

lemma freqTime_irred (m : TimeMode K) :
    freqTime m.irred.val = (freq m.1).map (· - m.2) :=
  combine_irred _ _

lemma freqTime_snd (ρ : UDual K) :
    freqTime (ρ.val.comp (.snd _ _)) = freq ρ :=
  (combine_comp_snd _ _).trans (aggregate_val _ _)

variable (H : OpenSubgroup K)

lemma freqSub_zero : freqSub H 0 = 0 :=
  combine_zero _

lemma freqSub_add (X Y : URep.Class (TimeGroup H)) :
    freqSub H (X + Y) = freqSub H X + freqSub H Y :=
  combine_add _ _ _

lemma freqSub_irred (m : TimeMode H) :
    freqSub H m.irred.val = (freqRestricted H m.1).map (· - m.2) :=
  combine_irred _ _

lemma freqSub_snd (ρ : UDual H) :
    freqSub H (ρ.val.comp (.snd _ _)) = freqRestricted H ρ :=
  (combine_comp_snd _ _).trans (aggregate_val _ _)

end Frequencies

end OAI.NumberTheory.Langlands.FundamentalCurve.Wave
