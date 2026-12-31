module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Horizon.Measure
public import OAI.NumberTheory.Langlands.TimeGroup.Measure
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Periodic probing forces invariance
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Horizon

open Langlands

open Set _root_.MeasureTheory Filter Topology Langlands.TimeGroup
open MeasureTheory.Measure
open scoped ENNReal

section Dense

variable {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

private theorem preserve_inv {d : X} (h : MeasurePreserving (· * d) μ μ) :
    MeasurePreserving (· * d⁻¹) μ μ :=
  h.symm (MeasurableEquiv.mulRight d)

theorem invariant_of_dense [μ.OuterRegular] [μ.InnerRegular] {D : Set X}
    (hd : Dense (Subgroup.closure D : Set X))
    (h : ∀ d ∈ D, MeasurePreserving (· * d) μ μ) : μ.IsMulRightInvariant := by
  have hg g (hg : g ∈ Subgroup.closure D) : MeasurePreserving (· * g) μ μ := by
    induction hg using Subgroup.closure_induction with
    | mem d hd => exact h d hd
    | one => simp only [mul_one]; exact MeasurePreserving.id μ
    | mul a b _ _ ha hb => simpa only [Function.comp_def, mul_assoc] using hb.comp ha
    | inv a _ ha => exact preserve_inv ha
  have le (d : X) (s : Set X) (hs : MeasurableSet s) : μ ((· * d) ⁻¹' s) ≤ μ s := by
    rw [(hs.preimage (measurable_mul_const d)).measure_eq_iSup_isCompact, s.measure_eq_iInf_isOpen]
    refine iSup_le fun K => iSup_le fun hKs => iSup_le fun hK =>
      le_iInf fun U => le_iInf fun hsu => le_iInf fun hu => ?_
    obtain ⟨u, v, -, hv, hKu, hdv, huv⟩ := generalized_tube_lemma hK
      (isCompact_singleton (x := d)) (hu.preimage continuous_mul)
      (by rintro ⟨x, _⟩ ⟨hx, rfl⟩; exact hsu (hKs hx))
    obtain ⟨g, hgD, hgv⟩ := hd.exists_mem_open hv ⟨d, hdv rfl⟩
    rw [← (hg g hgD).measure_preimage hu.measurableSet.nullMeasurableSet]
    exact measure_mono fun x hx => huv (show (x, g) ∈ u ×ˢ v from ⟨hKu hx, hgv⟩)
  refine ⟨fun d => ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_mul_const d) hs]
  refine le_antisymm (le d s hs) ?_
  simpa [← preimage_comp, Function.comp_def] using
    le d⁻¹ _ (hs.preimage (measurable_mul_const d))

end Dense

variable {G : Type*}

def time (z : TimeGroup G) : ℝ := z.1.toAdd

def strip (a L : ℝ) : Set (TimeGroup G) := time ⁻¹' Ioo a (a + L)

theorem continuous_time [TopologicalSpace G] :
    Continuous (time : TimeGroup G → ℝ) :=
  continuous_fst.toAdd

abbrev Marginal [MeasurableSpace G] (μ : Measure (TimeGroup G)) :=
  MeasurePreserving time μ volume

variable [MeasurableSpace G] {μ : Measure (TimeGroup G)}

theorem Marginal.strip_measure (hm : Marginal μ) (a L : ℝ) :
    μ (strip a L) = ENNReal.ofReal L := by
  rw [strip, hm.measure_preimage measurableSet_Ioo.nullMeasurableSet, Real.volume_Ioo,
    add_sub_cancel_left]

private theorem cover (hm : Marginal μ) (a : ℝ) {L : ℝ} (hL : 0 < L) :
    μ.restrict (⋃ n : ℤ, strip (a + n • L) L) = μ := by
  refine restrict_eq_self_of_ae_mem ?_
  have hae : ∀ᵐ t : ℝ ∂volume, t ∉ range (fun n : ℤ => a + n • L) :=
    by
      simpa only [ae_iff, not_not, ofPred_mem_eq] using
        (countable_range (fun n : ℤ => a + n • L)).measure_zero volume
  filter_upwards [hm.quasiMeasurePreserving.ae hae] with z hz
  obtain ⟨n, hn, -⟩ := existsUnique_sub_zsmul_mem_Ico hL (time z) a
  have hne : a + n • L ≠ time z := fun h => hz ⟨n, h⟩
  refine mem_iUnion.2 ⟨n, (le_sub_iff_add_le.mp hn.1).lt_of_ne hne, ?_⟩
  rw [add_right_comm]
  exact sub_lt_iff_lt_add.mp hn.2

variable [TopologicalSpace G]

private theorem finite (hm : Marginal μ) : IsLocallyFiniteMeasure μ := by
  constructor
  intro z
  refine ⟨strip (time z - 1) 2, ?_, ?_⟩
  · exact (isOpen_Ioo.preimage continuous_time).mem_nhds ⟨by linarith, by linarith⟩
  · rw [hm.strip_measure]
    exact ENNReal.ofReal_lt_top

variable [Group G] [IsTopologicalGroup G] [BorelSpace G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]

omit [CompactSpace G] [T2Space G] in
theorem Marginal.right (hm : Marginal μ) (d : TimeGroup G) :
    Marginal (μ.map (· * d)) := by
  refine ⟨hm.measurable, ?_⟩
  rw [Measure.map_map hm.measurable (measurable_mul_const d)]
  exact ((measurePreserving_add_right volume (time d)).comp hm).map_eq

/-- Probing on a tiling of strips forces invariance under a translation. -/
theorem preserve_of_probe (hm : Marginal μ) (a : ℝ) {L : ℝ} (hL : 0 < L) (d : TimeGroup G)
    (hp : ∀ n : ℤ, Probe μ (μ.map (· * d⁻¹)) (strip (a + n • L) L)) :
    MeasurePreserving (· * d) μ μ := by
  let ν := μ.map (· * d⁻¹)
  have hm' : Marginal ν := hm.right _
  suffices MeasurePreserving (· * d⁻¹) μ μ from by simpa using preserve_inv this
  refine ⟨measurable_mul_const _, Eq.symm ?_⟩
  change μ = ν
  rw [← cover hm a hL, ← cover hm' a hL, Measure.restrict_iUnion_congr]
  have := finite hm
  have := finite hm'
  intro n
  refine Probe.eq (ν := ν) (hp n) (isOpen_Ioo.preimage continuous_time) ?_ ?_
  · rw [hm.strip_measure, hm'.strip_measure]
  · rw [hm.strip_measure]; exact ENNReal.ofReal_ne_top

theorem eq_kappa (hm : Marginal μ) {D : Set (TimeGroup G)}
    (hd : Dense (Subgroup.closure D : Set (TimeGroup G)))
    (h : ∀ d ∈ D, MeasurePreserving (· * d) μ μ) : μ = kappa G := by
  have := finite hm
  have := invariant_of_dense hd h
  have hi : Marginal μ.inv := by
    refine ⟨hm.measurable, ?_⟩
    rw [Measure.inv, Measure.map_map hm.measurable measurable_inv]
    exact ((measurePreserving_neg volume).comp hm).map_eq
  have := finite hi
  obtain ⟨c, hc⟩ : ∃ c : NNReal, μ.inv = c • kappa G :=
    ⟨_, isMulLeftInvariant_eq_smul _ _⟩
  have hk : Marginal (kappa G) := preserving_toAdd.comp measurePreserving_fst
  have hs := hi.strip_measure 0 1
  rw [hc, Measure.smul_apply, hk.strip_measure, ENNReal.ofReal_one, ENNReal.smul_def,
    smul_eq_mul, mul_one] at hs
  have hc1 : c = 1 := by exact_mod_cast hs
  rw [← Measure.inv_inv μ, hc, hc1, one_smul, Measure.inv_eq_self]

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Horizon
