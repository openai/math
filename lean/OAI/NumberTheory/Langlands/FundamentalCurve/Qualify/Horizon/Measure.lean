module

public import Mathlib.MeasureTheory.Integral.Regular
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Measure identity from a local probing bound
-/

@[expose] public section

open Set MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Horizon

variable {X : Type*} [TopologicalSpace X]

/-- Continuous test with compact support inside U, values in [0,1]. -/
structure Test (U : Set X) (f : X → ℝ) : Prop where
  cont : Continuous f
  compact : IsCompact (tsupport f)
  sub : tsupport f ⊆ U
  range : ∀ x, f x ∈ Icc 0 1

variable [T2Space X] [MeasurableSpace X] [BorelSpace X] {μ ν : Measure X} {U : Set X}

/-- Probing with disjoint tests can't detect more than the mass of U. -/
def Probe (μ ν : Measure X) (U : Set X) : Prop :=
  ∀ f g : X → ℝ, Test U f → Test U g → Disjoint (tsupport f) (tsupport g) →
    (∫ x, f x ∂μ) + (∫ x, g x ∂ν) ≤ μ.real U

private theorem integral_lb [IsFiniteMeasureOnCompacts μ] {K : Set X} (hK : IsCompact K)
    {f : X → ℝ} (hf : Test U f) (h : EqOn f (fun _ => 1) K) :
    μ.real K ≤ ∫ x, f x ∂μ := by
  have hi : Integrable f μ := hf.cont.integrable_of_hasCompactSupport hf.compact
  calc μ.real K
    _ = ∫ x in K, f x ∂μ := by
      rw [setIntegral_congr_fun hK.measurableSet h, setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ _ := setIntegral_le_integral hi (Eventually.of_forall fun x => (hf.range x).1)

variable [LocallyCompactSpace X] [SecondCountableTopology X]
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]

private theorem compact_le (hU : IsOpen U) (hm : μ U = ν U) (hfin : μ U ≠ ∞)
    (hp : Probe μ ν U) {K : Set X} (hK : IsCompact K) (hs : K ⊆ U) :
    ν K ≤ μ K := by
  have h1 : μ (U \ K) ≤ μ U - ν K := by
    have hopen := hU.sdiff hK.isClosed
    rw [hopen.measure_eq_iSup_isCompact]
    refine iSup_le fun L => iSup_le fun hLs => iSup_le fun hL =>
      ENNReal.le_sub_of_add_le_right (hK.measure_lt_top).ne ?_
    obtain ⟨f, hf, hfK, hfs, hfr⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hL hopen hLs
    obtain ⟨g, hg, hgK, hgs, hgr⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
      hK (hU.sdiff hfK.isClosed) (fun _ hx => ⟨hs hx, fun hx' => (hfs hx').2 hx⟩)
    have hft : Test U f := ⟨f.continuous, hfK, fun _ hx => (hfs hx).1, hfr⟩
    have hgt : Test U g := ⟨g.continuous, hgK, fun _ hx => (hgs hx).1, hgr⟩
    have dis : Disjoint (tsupport f) (tsupport g) :=
      disjoint_left.2 fun _ hx hy => (hgs hy).2 hx
    rw [← ENNReal.toReal_le_toReal
        (ENNReal.add_ne_top.2 ⟨hL.measure_lt_top.ne, hK.measure_lt_top.ne⟩) hfin,
      ENNReal.toReal_add hL.measure_lt_top.ne hK.measure_lt_top.ne]
    exact (add_le_add (integral_lb hL hft hf) (integral_lb hK hgt hg)).trans
      (hp f g hft hgt dis)
  apply ENNReal.le_of_add_le_add_left (a := μ (U \ K))
    (ne_top_of_le_ne_top hfin (measure_mono sdiff_subset))
  calc
    _ ≤ (μ U - ν K) + ν K := add_le_add_left h1 _
    _ = μ U := tsub_add_cancel_of_le (hm ▸ measure_mono hs)
    _ = μ (U \ K) + μ K := by
      rw [measure_sdiff hs hK.measurableSet.nullMeasurableSet hK.measure_lt_top.ne,
        tsub_add_cancel_of_le (measure_mono hs)]

theorem Probe.eq (hp : Probe μ ν U) (hU : IsOpen U) (hm : μ U = ν U) (hfin : μ U ≠ ∞) :
    μ.restrict U = ν.restrict U := by
  have rev : Probe ν μ U := by
    intro g f hg hf hd
    rw [add_comm, Measure.real, ← hm]
    exact hp f g hf hg hd.symm
  ext s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
  have h := hs.inter hU.measurableSet
  rw [h.measure_eq_iSup_isCompact, h.measure_eq_iSup_isCompact]
  refine iSup_congr fun K => iSup_congr fun hsub => iSup_congr fun hK => ?_
  have hs := hsub.trans inter_subset_right
  exact le_antisymm (compact_le hU hm.symm (hm ▸ hfin) rev hK hs)
    (compact_le hU hm hfin hp hK hs)

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Horizon
