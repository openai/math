module

public import OAI.NumberTheory.Langlands.MotionMeasure
public import OAI.NumberTheory.Langlands.Place.Weight
import OAI.NumberTheory.Langlands.MotionIndex
import OAI.NumberTheory.Langlands.PointRestrict
import OAI.NumberTheory.Langlands.WeightSum
import OAI.NumberTheory.Langlands.PlacesFrobenius

/-! # Field place proportions -/

public section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory
open scoped ENNReal

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
variable {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

private noncomputable def mass (v : Place F) : ℝ :=
  (placeMeasure K).real (placeFiber K ι v)

private lemma sum_mass {E : Type} [Field E] [NumberField E] (i : ClosureHom ℚ E)
    (v : Place F) (f : F →+* E) :
    ∑ w ∈ v.over f, mass K i w = mass K ι v := by
  obtain ⟨a,ha⟩ := MotionArc.exists_arc K ι i (.of f)
  have hmap (x : PlacePt K) :
      (((1 : Multiplicative ℝ), a.k) • x).place ι = (x.place i).restrict f := by
    rw [x.place_arc a, ha]; rfl
  let z : TimeGroup K := (1,a.k)
  have e : (fun x => z • x) ⁻¹' placeFiber K ι v =
      ⋃ w ∈ v.over f, placeFiber K i w := by
    ext x
    simp [z, hmap]
  unfold mass
  rw [measureReal_def, ← measure_preimage_smul _ z, e, measure_biUnion_finset,
      ENNReal.toReal_sum]
  · rfl
  · exact fun w _ => (isCompact_placeFiber K i w).measure_lt_top.ne
  · exact fun w _ w' _ ne => Set.disjoint_left.mpr fun x hx hx' => ne ((Eq.symm hx).trans hx')
  · exact fun w _ => measurableSet_placeFiber ..


private lemma mass_smul (v : Place F) (σ : Gal(F/ℚ)) :
    mass K ι (σ • v) = mass K ι v := by
  classical
  have e : v.over σ.toRingHom = {σ • v} := by
    ext
    rw [Place.mem_over, Finset.mem_singleton, Place.restrict_aut, inv_smul_eq_iff]
  simpa only [e, Finset.sum_singleton] using sum_mass K ι ι v σ.toRingHom

private lemma galois_mass [IsGalois ℚ F] (v : Place F) : mass K ι v = v.weight := by
  let p := v.restrict (algebraMap ℚ F)
  let S := p.over (algebraMap ℚ F)
  have hv : v ∈ S := (Place.mem_over ..).mpr rfl
  have h : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ⟨_,hv⟩).ne'
  apply mul_left_cancel₀ h
  rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_const]
  have ht (w : Place F) (hw : w ∈ S) : ∃ σ : Gal(F/ℚ), σ • v = w :=
    Place.exists_smul_eq ((Place.mem_over ..).mp hw).symm
  calc
    _ = ∑ w ∈ S, mass K ι w := by
      refine Finset.sum_congr rfl fun w hw => ?_
      obtain ⟨σ,rfl⟩ := ht w hw
      exact (mass_smul K ι v σ).symm
    _ = 1 := by
      rw [sum_mass K (.id ℚ), mass, measureReal_def, placeMeasure_apply, ENNReal.toReal_one]
    _ = ∑ w ∈ S, w.weight := by rw [Place.sum_weight_over, Place.weight_rat]
    _ = _ := by
      refine Finset.sum_congr rfl fun w hw => ?_
      obtain ⟨σ,rfl⟩ := ht w hw
      exact v.weight_smul σ

private lemma embed_galois (F : Type) [Field F] [NumberField F] :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E), IsGalois ℚ E ∧ Nonempty (F →+* E) := by
  let E := IntermediateField.normalClosure ℚ F (AlgClosure ℚ)
  let f : F →ₐ[ℚ] AlgClosure ℚ := IsAlgClosed.lift
  have : FiniteDimensional ℚ E := normalClosure.is_finiteDimensional ..
  exact ⟨E, inferInstance, ⟨⟩, IsGalois.normalClosure ..,
    ⟨(f.codRestrict E.toSubalgebra (fun x => f.fieldRange_le_normalClosure ⟨_,rfl⟩)).toRingHom⟩⟩

private lemma mass_eq_weight (v : Place F) : mass K ι v = v.weight := by
  obtain ⟨E, _, _, _, ⟨f⟩⟩ := embed_galois F
  let i := ClosureHom.of (algebraMap ℚ E)
  rw [← sum_mass K ι i v f, ← Place.sum_weight_over v f]
  exact Finset.sum_congr rfl fun _ _ => galois_mass K i _

lemma placeMeasure_weight (v : Place F) :
    placeMeasure K (placeFiber K ι v) = ENNReal.ofReal v.weight := by
  rw [← mass_eq_weight K ι, mass, measureReal_def, ENNReal.ofReal_toReal
    (isCompact_placeFiber K ι v).measure_lt_top.ne]

lemma placeMeasure_placeFiber (v : Place F) :
    placeMeasure K (placeFiber K ι v) = (absDegree v.Comp : ℝ≥0∞) / (KF K ι).index := by
  rw [placeMeasure_weight, Place.weight, KF.index, ENNReal.ofReal_div_of_pos
    (Nat.cast_pos.mpr Module.finrank_pos)]
  simp

end OAI.NumberTheory.Langlands
