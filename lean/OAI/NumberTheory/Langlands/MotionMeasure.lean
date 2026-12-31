module

public import OAI.NumberTheory.Langlands.PlacePt.PointTopology
public import OAI.NumberTheory.Langlands.MotionPeriod
public import OAI.NumberTheory.Langlands.TimeGroup.Orbit

/-! # Invariant measure on the compact-place points -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory Set TimeGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]

instance : MeasurableSpace (PlacePt K) := borel _
instance : BorelSpace (PlacePt K) := ⟨rfl⟩

variable {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

lemma measurableSet_placeFiber (v : Place F) : MeasurableSet (placeFiber K ι v) :=
  (isOpen_placeFiber K ι v).measurableSet

lemma sum_restrict_placeFiber (μ : Measure (PlacePt K)) :
    Measure.sum (fun v => μ.restrict (placeFiber K ι v)) = μ := by
  rw [← Measure.restrict_iUnion _ (measurableSet_placeFiber K ι)]
  · rw [show ⋃ v, placeFiber K ι v = univ from eq_univ_of_forall fun x =>
      mem_iUnion.mpr ⟨x.place ι, rfl⟩, Measure.restrict_univ]
  · exact fun _ _ hv => disjoint_left.mpr fun x hx hy => hv (Eq.trans (Eq.symm hx) hy)

variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]

private def choosePt (p : Place ℚ) := (PlacePt.place_surjective K (.id ℚ) p).choose

/-- Invariant probability on a rational place orbit. -/
def placeProb (p : Place ℚ) : Measure (PlacePt K) :=
  orbitProb (choosePt K p).D (choosePt K p)

instance (p : Place ℚ) : IsProbabilityMeasure (placeProb K p) := by
  unfold placeProb; infer_instance

instance (p : Place ℚ) :
    SMulInvariantMeasure (TimeGroup K) (PlacePt K) (placeProb K p) :=
  (choosePt K p).hasPeriod.orbit_invariant (fun d => d.property)

lemma placeProb_ae (p : Place ℚ) :
    ∀ᵐ x ∂(placeProb K p), x.rational = p := by
  unfold PlacePt.rational
  rw [placeProb, orbitProb_eq_map, ae_map_iff (by fun_prop) (measurableSet_placeFiber K (.id ℚ) p)]
  exact Filter.Eventually.of_forall fun z => (PlacePt.rational_smul _ _).trans
    (PlacePt.place_surjective K (.id ℚ) p).choose_spec

lemma placeProb_rational (x : PlacePt K) :
    placeProb K x.rational = orbitProb x.D x :=
  x.hasPeriod.eq_orbitProb (fun d => d.property)
    ((placeProb_ae K x.rational).mono fun y hy => (x.rational_eq y).mp hy.symm)

/-- The invariant measure with mass one on each rational orbit. -/
@[expose] def placeMeasure : Measure (PlacePt K) := Measure.sum (placeProb K)

instance : SMulInvariantMeasure (TimeGroup K) (PlacePt K) (placeMeasure K) := by
  constructor
  intro g s hs
  rw [placeMeasure, Measure.sum_apply _ (by measurability), Measure.sum_apply _ hs]
  simp


lemma restrict_placeMeasure (p : Place ℚ) :
    (placeMeasure K).restrict (placeFiber K (.id ℚ) p) = placeProb K p := by
  ext s hs
  rw [placeMeasure, Measure.restrict_sum _ (measurableSet_placeFiber ..), Measure.sum_apply _ hs,
    tsum_eq_single p]
  · rw [Measure.restrict_eq_self_of_ae_mem (by exact placeProb_ae K p)]
  · intro q h
    rw [Measure.restrict_eq_zero.mpr, Measure.coe_zero, Pi.zero_apply]
    have : ∀ᵐ x ∂(placeProb K q), x ∉ placeFiber K (.id ℚ) p :=
      (placeProb_ae K q).mono fun x hx h' => h (hx.symm.trans h')
    simpa only [ae_iff, not_not, ofPred_mem_eq] using this

lemma placeMeasure_apply (p : Place ℚ) :
    placeMeasure K (placeFiber K (.id ℚ) p) = 1 := by
  rw [← Measure.restrict_apply_univ, restrict_placeMeasure, measure_univ]

instance : IsLocallyFiniteMeasure (placeMeasure K) :=
  ⟨fun x => ⟨_, (isOpen_placeFiber K (.id ℚ) x.rational).mem_nhds rfl,
    by rw [placeMeasure_apply]; simp⟩⟩

theorem placeMeasure_unique (μ : Measure (PlacePt K))
    [SMulInvariantMeasure (TimeGroup K) (PlacePt K) μ]
    (h : ∀ p, μ (placeFiber K (.id ℚ) p) = 1) : μ = placeMeasure K := by
  rw [← sum_restrict_placeFiber K (.id ℚ) μ, placeMeasure]
  congr 1
  funext p
  obtain ⟨x,rfl⟩ := PlacePt.place_surjective K (.id ℚ) p
  let S := placeFiber K (.id ℚ) x.rational
  have hs : MeasurableSet S := measurableSet_placeFiber ..
  change μ.restrict S = placeProb K x.rational
  have : IsProbabilityMeasure (μ.restrict S) := ⟨by rw [Measure.restrict_apply_univ]; exact h _⟩
  have : SMulInvariantMeasure (TimeGroup K) (PlacePt K) (μ.restrict S) := by
    constructor
    intro g A hA
    rw [Measure.restrict_apply (by measurability), Measure.restrict_apply hA,
      ← measure_preimage_smul μ g (A ∩ S), preimage_inter]
    congr 2
    ext y
    change y.rational = _ ↔ (g • y).rational = _
    rw [PlacePt.rational_smul]
  rw [placeProb_rational]
  exact x.hasPeriod.eq_orbitProb (fun d => d.property)
    ((ae_restrict_mem hs).mono fun y hy => (x.rational_eq y).mp (Eq.symm hy))

end OAI.NumberTheory.Langlands
