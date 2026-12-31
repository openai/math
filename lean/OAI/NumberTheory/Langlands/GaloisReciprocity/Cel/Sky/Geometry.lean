module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Tape
public import OAI.NumberTheory.Langlands.Profile.Mass

/-! Band geometry. -/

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
  {e A : Amp} {I : Finset ℤ} {i j : ℤ}

lemma band_disjoint (h : i ≠ j) : Disjoint (band e i) (band e j) := by
  wlog hij : i < j generalizing i j
  · exact (this h.symm (by omega)).symm
  rw [Set.disjoint_left]
  intro x hx hy
  have : (i : ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
  have := mul_le_mul_of_nonneg_right this e.pos.le
  apply (not_lt_of_ge hy.1)
  refine lt_of_lt_of_le hx.2 ?_
  unfold tick
  linarith

lemma band_unique {x : ℝ} (hx : x ∈ band e i) (hy : x ∈ band e j) : i = j :=
  by_contra fun h => Set.disjoint_left.mp (band_disjoint h) hx hy

lemma volume_band (e i) : volume (band e i) = ENNReal.ofReal e.val := by
  simp [band, Real.volume_Ico, tick]

lemma band_meas : MeasurableSet (band e i) := measurableSet_Ico

lemma band_box (hi : i ∈ I) : band e i ⊆ box e I :=
  Set.subset_biUnion_of_mem hi

lemma box_mono {J} (h : I ⊆ J) : box e I ⊆ box e J :=
  Set.iUnion_mono fun _ => Set.iUnion_mono' fun hi => ⟨h hi, Set.Subset.rfl⟩

lemma box_meas : MeasurableSet (box e I) :=
  .iUnion fun _ => .iUnion fun _ => band_meas

lemma box_exists (e : Amp) {s : Set ℝ} (hs : IsCompact s) :
    ∃ I, s ⊆ box e I := by
  obtain ⟨a, ha⟩ := hs.bddBelow
  obtain ⟨b, hb⟩ := hs.bddAbove
  refine ⟨Finset.Icc ⌊a / e.val⌋ ⌊b / e.val⌋, fun x hx =>
    band_box (i := ⌊x / e.val⌋) (Finset.mem_Icc.mpr ⟨Int.floor_mono
      (div_le_div_of_nonneg_right (ha hx) e.pos.le), Int.floor_mono
      (div_le_div_of_nonneg_right (hb hx) e.pos.le)⟩) ?_⟩
  have h := (div_lt_iff₀ e.pos).mp (Int.lt_floor_add_one (x / e.val))
  have g := (le_div_iff₀ e.pos).mp (Int.floor_le (x / e.val))
  constructor <;> unfold tick <;> linarith

lemma box_compact : IsCompact (closure (box e I)) :=
  (I.finite_toSet.isCompact_biUnion (f := fun i => Set.Icc (tick e i 0) (tick e i e.val))
    (fun _ _ => isCompact_Icc)).closure_of_subset
      (Set.iUnion_mono fun _ => Set.iUnion_mono fun _ => Set.Ico_subset_Icc_self)

lemma volume_box (e I) : volume (box e I) = I.card * ENNReal.ofReal e.val := by
  unfold box
  rw [measure_biUnion_finset (fun _ _ _ _ h => band_disjoint h) (fun _ _ => band_meas)]
  simp [volume_band]

lemma capacity_nonneg : 0 ≤ capacity e A I :=
  mul_nonneg (mul_nonneg (by positivity) e.pos.le) A.pos.le

@[simp] lemma mem_tube (z : TimeGroup K) (s) : z ∈ tube K s ↔ z.1.toAdd ∈ s := by
  simp [tube]

lemma tube_meas {s} (hs : MeasurableSet s) : MeasurableSet (tube K s) :=
  hs.prod MeasurableSet.univ

lemma tube_compact {s} (hs : IsCompact (closure s)) : IsCompact (closure (tube K s)) := by
  rw [tube, closure_prod_eq, closure_univ]
  exact hs.prod isCompact_univ

variable (K) in
lemma kappa_tube (s) : kappa K (tube K s) = volume s := by
  rw [kappa, tube, Measure.prod_prod, measure_univ, mul_one]
  rfl

lemma laneLaw_ac : laneLaw K e i ≪ kappa K := by
  intro s h
  simp [laneLaw, Measure.absolutelyContinuous_of_le (Measure.restrict_le_self (s := tube K (band e i))
    (μ := kappa K)) h]

lemma laneLaw_ae : ∀ᵐ z ∂laneLaw K e i, z.1.toAdd ∈ band e i := by
  simp_rw [← mem_tube, laneLaw, ae_iff, Measure.smul_apply]
  rw [(ae_iff.mp (ae_restrict_mem (μ := kappa K) (tube_meas band_meas))), smul_zero]

lemma laneLaw_snd (e i) : (laneLaw K e i).map Prod.snd = haarProb K := by
  ext s hs
  rw [Measure.map_apply measurable_snd hs, laneLaw, Measure.smul_apply,
    Measure.restrict_apply' (tube_meas band_meas), tube]
  have : Prod.snd ⁻¹' s ∩ ((toAdd ⁻¹' band e i) ×ˢ Set.univ) = (toAdd ⁻¹' band e i) ×ˢ s := by
    ext; simp [and_comm]
  rw [this, kappa, Measure.prod_prod, smul_eq_mul, ← mul_assoc]
  change _ * volume (band e i) * _ = _
  rw [volume_band, ← ENNReal.ofReal_mul (by exact inv_nonneg.mpr e.pos.le),
    inv_mul_cancel₀ e.pos.ne', ENNReal.ofReal_one, one_mul]

instance : IsProbabilityMeasure (laneLaw K e i) where
  measure_univ := by
    change laneLaw K e i (Prod.snd ⁻¹' Set.univ) = _
    rw [← Measure.map_apply_of_aemeasurable measurable_snd.aemeasurable MeasurableSet.univ,
      laneLaw_snd, measure_univ]

@[fun_prop] lemma lane_cont {X : Type} [TopologicalSpace X] :
    Continuous (lane i : Tape e X → _) := by unfold lane tick; fun_prop

@[fun_prop] lemma contact_cont : Continuous (contact e i j) := by
  unfold contact tick; fun_prop

lemma contact_pos (e i j z) : 0 < contact e i j z :=
  mul_pos e.pos (Real.exp_pos _)

variable (K) in
def roof (e A : Amp) (I : Finset ℤ) : Profile K :=
  .strip (s := tube K (box e I)) (tube_meas box_meas) (tube_compact box_compact) ⟨_, A.pos.le⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma roof_apply (z : TimeGroup K) :
    roof K e A I z = if z.1.toAdd ∈ box e I then A.val else 0 := by
  simp [roof, Set.indicator]
  rfl

lemma fits_iff (f : Profile K) : Fits e A I f ↔ f ≤ roof K e A I := by
  constructor
  · intro h z
    rw [roof_apply]
    split
    · exact h.bound z
    · exact (h.supp _ ‹_›).le
  · intro h
    constructor
    · intro z
      refine (h z).trans ?_
      rw [roof_apply]
      split
      · exact le_rfl
      · exact A.pos.le
    · intro z hz
      exact le_antisymm (by simpa [roof_apply, hz] using h z) (f.nonneg_apply _)

lemma roof_mass : (roof K e A I).mass = capacity e A I := by
  erw [roof, Profile.mass_strip, Measure.real, kappa_tube, volume_box, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_ofReal e.pos.le]
  rfl

variable {f g : Profile K}

lemma Fits.le (h : Fits e A I f) : f ≤ roof K e A I := (fits_iff _).mp h

lemma Fits.mass_le (h : Fits e A I f) : f.mass ≤ capacity e A I :=
  (Profile.mass_le_mass h.le).trans roof_mass.le

lemma Fits.sup (h : Fits e A I f) (h' : Fits e A I g) : Fits e A I (f ⊔ g) :=
  (fits_iff _).mpr (sup_le h.le h'.le)

lemma Fits.mono (h : Fits e A I f) (h' : g ≤ f) : Fits e A I g :=
  (fits_iff _).mpr (h'.trans h.le)

lemma exists_fit (e : Amp) (f : Profile K) :
    ∃ (I : Finset ℤ) (R : ℝ), ∀ (J : Finset ℤ) (A : Amp),
      I ⊆ J → R ≤ A.val → Fits e A J f := by
  obtain ⟨R, hR⟩ := f.bdd
  obtain ⟨I, hI⟩ := box_exists e (f.hasCompactSupport.image
    (show Continuous fun z : TimeGroup K => z.1.toAdd by fun_prop))
  refine ⟨I, R, fun J A hij ha => ⟨fun z => ?_, fun z hz => ?_⟩⟩
  · exact le_trans (by simpa only [Profile.norm_apply] using hR z) ha
  · exact image_eq_zero_of_notMem_tsupport (fun h => hz (box_mono hij (hI ⟨z, h, rfl⟩)))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
