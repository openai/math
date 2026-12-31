module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.Map

public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

variable {S : Type} [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
  (A : ℝ → Set S)

theorem random_threshold (ha : Antitone A) (hm : ∀ t, MeasurableSet (A t))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : ∀ t, P (A t) = μ (Ici t)) :
    ∃ X : S → ℝ, Measurable X ∧ P.map X = μ ∧
      ∀ t, A t =ᵐ[P] X ⁻¹' Ici t := by
  let Z (s : S) := ⨆ (t : ℝ) (_ : s ∈ A t), (t : EReal)
  have high s t (hs : s ∈ A t) : (t : EReal) ≤ Z s :=
    le_iSup₂ (f := fun (t : ℝ) (_ : s ∈ A t) => (t : EReal)) t hs
  have low s (t : ℝ) (hs : (t : EReal) < Z s) : s ∈ A t := by
    obtain ⟨u,h⟩ := lt_iSup_iff.mp hs
    obtain ⟨hu,htu⟩ := lt_iSup_iff.mp h
    exact ha (EReal.coe_le_coe_iff.mp htu.le) hu
  let Q (a : EReal) := {q : ℚ // a < ((q : ℝ) : EReal)}
  have bt {a b} (h : a < b) : ∃ q : Q a, ((q.val : ℝ) : EReal) < b := by
    obtain ⟨q, h1, h2⟩ := EReal.exists_rat_btwn_of_lt h
    exact ⟨⟨q, by simpa⟩, by simpa⟩
  have pre a : Z ⁻¹' Ioi a = ⋃ q : Q a, A q.val := by
    ext s
    rw [mem_preimage, mem_Ioi, mem_iUnion]
    constructor
    · intro hs
      obtain ⟨q, hq⟩ := bt hs
      exact ⟨q, low _ _ hq⟩
    · rintro ⟨q,hq⟩
      exact q.property.trans_le (high _ _ hq)
  have pre' a : Real.toEReal ⁻¹' Ioi a = ⋃ q : Q a, Ici (q.val : ℝ) := by
    ext x
    rw [mem_preimage, mem_Ioi, mem_iUnion]
    constructor
    · intro hx
      obtain ⟨q,hq⟩ := bt hx
      exact ⟨q,EReal.coe_le_coe_iff.mp hq.le⟩
    · rintro ⟨q,hq⟩
      exact q.property.trans_le (EReal.coe_le_coe_iff.mpr hq)
  have mZ : Measurable Z := measurable_of_Ioi fun a => by
    rw [pre]; exact .iUnion fun _ => hm _
  have mc := measurable_coe_real_ereal
  have law : P.map Z = μ.map Real.toEReal := by
    apply Measure.ext_of_Iic
    intro a
    have h1 := (Measure.isProbabilityMeasure_map_iff (μ := P) mZ.aemeasurable).mpr inferInstance
    have h2 := (Measure.isProbabilityMeasure_map_iff (μ := μ) mc.aemeasurable).mpr inferInstance
    rw [← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi,
      prob_compl_eq_one_sub measurableSet_Ioi,
      Measure.map_apply mZ measurableSet_Ioi, Measure.map_apply mc measurableSet_Ioi, pre, pre']
    have hq : Monotone (fun q : Q a => (q.val : ℝ)) :=
      fun _ _ h => Rat.cast_le.mpr h
    have hi : Antitone fun q : Q a => Ici (q.val : ℝ) :=
      fun _ _ h => Ici_subset_Ici.mpr (hq h)
    have hj : Antitone fun q : Q a => A q.val := ha.comp_monotone hq
    rw [hj.measure_iUnion, hi.measure_iUnion]
    simp_rw [h]
  refine ⟨EReal.toReal ∘ Z, measurable_ereal_toReal.comp mZ, ?_, fun t => ?_⟩
  · rw [← Measure.map_map measurable_ereal_toReal mZ, law,
      Measure.map_map measurable_ereal_toReal mc]; simp [Function.comp_def]
  · have ha' : A t =ᵐ[P] Z ⁻¹' Ici (t : EReal) := by
      refine ae_eq_of_subset_of_measure_ge (fun _ => high _ _) ?_ (hm t).nullMeasurableSet
        (measure_ne_top _ _)
      have c : Real.toEReal ⁻¹' Ici (t : EReal) = Ici t := Set.ext fun _ => EReal.coe_le_coe_iff
      rw [← Measure.map_apply mZ measurableSet_Ici, law, Measure.map_apply mc measurableSet_Ici,
        c, h]
    refine ha'.trans ?_
    suffices ∀ᵐ y ∂(P.map Z), (y ∈ Ici (t : EReal)) = (y.toReal ∈ Ici t) from
      ae_of_ae_map mZ.aemeasurable this
    rw [law, ae_map_iff mc.aemeasurable]
    · simp
    · exact measurableSet_eq_fun (measurableSet_Ici.mem) (measurableSet_Ici.mem.comp measurable_ereal_toReal)

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
