module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Roster
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore

/-!
# Band regions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open ArithmeticIntersections Arith
open scoped Ac

open TimeGroup Set

variable {L : ℝ} {G : Type} {B C : Box L}

def band (B : Box L) : Set (TimeGroup G) :=
  {z | z.1.toAdd ∈ B.band.region}

lemma scale_bounds {z : TimeGroup G} (h : z ∈ band B) :
    B.band.lower ≤ scale z ∧ scale z ≤ B.band.upper :=
  ⟨Real.exp_le_exp.mpr h.1.le, Real.exp_le_exp.mpr h.2⟩

lemma band_mono (le : C ≤ B) : band C ⊆ (band B : Set (TimeGroup G)) :=
  fun _ hz => ⟨le.1.1.trans_lt hz.1, hz.2.trans le.1.2⟩

variable [MeasurableSpace G]

lemma meas_band (B : Box L) : MeasurableSet (band B : Set (TimeGroup G)) :=
  measurableSet_Ioc.preimage (show Measurable (fun z : TimeGroup G => z.1.toAdd) from measurable_fst)

variable [TopologicalSpace G] [CompactSpace G]
open Classical in
lemma crop_band (le : C ≤ B) (age : C.age = B.age) :
    (B.profile (G := G)).restrict (meas_band C) = C.profile := by
  ext z
  by_cases hz : z.1.toAdd ∈ C.band.region
  · rw [Profile.coe_restrict, indicator_of_mem (show z ∈ band C from hz), B.profile_apply,
      C.profile_apply, ite_eq_left hz,
      ite_eq_left (show z.1.toAdd ∈ B.band.region from band_mono le hz), age]
  · rw [Profile.coe_restrict, indicator_of_notMem (show z ∉ band C from hz),
      C.profile_apply, ite_eq_right hz]

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
