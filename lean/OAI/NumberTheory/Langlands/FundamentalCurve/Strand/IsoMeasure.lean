module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Folds
import OAI.NumberTheory.Langlands.MotionPeriod
import OAI.NumberTheory.Langlands.TimeGroup.Orbit

/-! Measure theory under an isomorphism of groups and spaces. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand

open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
variable {B' : Base} [B'.R.NeutralTensor] {T' : Tower B'} {M : T'.Level}

open TimeGroup Tower.Level

section Compact

variable [Grid L]

lemma compact_prob (x : L.Pt) (hx : ¬ Away x) :
    IsProbabilityMeasure (orbitLaw x) := by
  constructor
  rw [← eta_on_track, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  exact eta_compact ⟨x,not_not.mp hx⟩

variable [SecondCountableTopology L.K]

lemma compact_unique (x : L.Pt) (hx : ¬ Away x)
    (μ : Measure L.Pt) [IsProbabilityMeasure μ]
    (hμ : ∀ z : L.Z, μ.map (z • ·) = μ)
    (ae : ∀ᵐ y ∂μ, y ∈ track x) :
    μ = orbitLaw x := by
  let p : L.CompactPt := ⟨x,not_not.mp hx⟩
  let D : ClosedSubgroup L.Z :=
    ⟨MulAction.stabilizer L.Z p, isClosed_eq (continuous_id.smul continuous_const)
      continuous_const⟩
  have h := Place.hasPeriod _ D p.times
  have fixx : ∀ d : D, (d : L.Z) • x = x := fun d =>
    congrArg (·.pt) (show (d : L.Z) • p = p from d.property)
  have unique (ν : Measure L.Pt) [IsProbabilityMeasure ν]
      (inv : ∀ z : L.Z, ν.map (z • ·) = ν)
      (ha : ∀ᵐ y ∂ν, y ∈ track x) : ν = orbitProb D x := by
    have : SMulInvariantMeasure L.Z L.Pt ν := ⟨fun z s hs => by
      rw [← Measure.map_apply (continuous_const_smul z).measurable hs, inv]⟩
    exact h.eq_orbitProb fixx ha
  have := compact_prob x hx
  exact (unique μ hμ ae).trans (unique _ (orbitLaw_inv x) (orbitLaw_ae x)).symm

end Compact

omit [B.R.NeutralTensor] [B'.R.NeutralTensor] in
lemma iso_kappa [SecondCountableTopology L.K] (q : M.Z ≃ₜ* L.Z)
    (time : ∀ z, (q z).1 = z.1) : MeasurePreserving q (kappa M.K) (kappa L.K) := by
  have hq : Measurable q := q.continuous.measurable
  refine ⟨hq, ?_⟩
  let w : L.Z → ℝ := fun z => z.1.toAdd
  have u : MeasurePreserving (w ∘ q) (kappa M.K) volume := by
    simpa only [Function.comp_def, w, time] using kappa_time M
  let μ := (kappa M.K).map q
  change μ = _
  have h : MeasurePreserving w μ volume := by
    refine ⟨(kappa_time L).measurable, ?_⟩
    unfold μ
    rw [Measure.map_map (kappa_time L).measurable hq, u.map_eq]
  have : μ.IsHaarMeasure := q.isHaarMeasure_map _
  have e := Measure.isMulLeftInvariant_eq_smul μ (kappa L.K)
  have c := h.measure_preimage
    (show NullMeasurableSet (Ioo 0 1) volume from measurableSet_Ioo.nullMeasurableSet)
  rw [e, Measure.smul_apply, (kappa_time L).measure_preimage measurableSet_Ioo.nullMeasurableSet] at c
  simp [ENNReal.smul_def] at c
  rwa [c, one_smul] at e

lemma folds_iso [Grid L] [Grid M] [SecondCountableTopology L.K]
    (φ : M.Pt ≃ₜ L.Pt) (q : M.Z ≃ₜ* L.Z)
    (time : ∀ z, (q z).1 = z.1) (acts : ∀ z y, φ (z • y) = q z • φ y) :
    Folds φ q := by
  have im y : φ '' track y = track (φ y) := by
    apply Subset.antisymm
    · rintro _ ⟨_,⟨z,rfl⟩,rfl⟩
      exact ⟨_,(acts z y).symm⟩
    · rintro _ ⟨z,rfl⟩
      obtain ⟨z,rfl⟩ := q.surjective z
      exact ⟨_,⟨z,rfl⟩,acts z y⟩
  have away y : Away (φ y) ↔ Away y := by
    change (¬ IsCompact (track _)) ↔ (¬ IsCompact (track _))
    rw [← im, φ.isCompact_image]
  refine ⟨φ.continuous, φ.surjective, fun y => ?_, acts, away, time, iso_kappa q time, ?_⟩
  · rw [← im, preimage_image_eq _ φ.injective]
  · intro y hy
    have := compact_prob y hy
    have := (Measure.isProbabilityMeasure_map_iff (μ := orbitLaw y) φ.measurable.aemeasurable).mpr inferInstance
    apply compact_unique _ ((away y).not.mpr hy)
    · intro z
      obtain ⟨z,rfl⟩ := q.surjective z
      have m := continuous_const_smul (T := M.Pt) z
      rw [Measure.map_map (continuous_const_smul (q z)).measurable φ.measurable,
        ← show φ ∘ (z • ·) = (q z • ·) ∘ φ from funext (acts z),
        ← Measure.map_map φ.measurable m.measurable, orbitLaw_inv]
    · rw [ae_map_iff φ.measurable.aemeasurable ?_, ← im]
      exact (orbitLaw_ae y).mono fun _ h => mem_image_of_mem _ h
      exact (open_track _).measurableSet

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand
