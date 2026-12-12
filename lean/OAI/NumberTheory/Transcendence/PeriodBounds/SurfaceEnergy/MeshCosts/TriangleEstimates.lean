module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.FiniteCostEstimates
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SurfaceCosts
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.EnergyEstimates
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.TriangleCover
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.FaceDensity
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.BondDomination

/-!
# TriangleEstimate cost

As in `Spectrum`, compute mass by squeezing between closed and open triangles.
Here leave a small gap controlled by `wallet`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

open scoped ENNReal

universe u v

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
  [MeasurableSpace S] [BorelSpace S]
  {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
  {g : ConformalMetric S} {p : T → S}
  {X : Type u} [MetricSpace X] {f : T → X} {r : Depth S}
  {ι : Type} [Finite ι]

private lemma enough_quilt [GridBounds.{v}] [CuspComparison.{v}] (hp : Coast g p)
    (hf : r.Span g p f)
    (s : ι → Stamp p)
    (hd : Pairwise (fun i j => Disjoint (s i).center (s j).center))
    {ε : ℝ} (hε : 0 < ε)
    (gap : ((2 : ℝ≥0∞) • r.wallet g) (⋃ i, (s i).printSet)ᶜ < ENNReal.ofReal ε) :
    TriangleEstimate.{u,v} p f ε (fun i => f ∘ (s i).c) := by
  intro Y _ _ _ _ B hB ρ hρ h hh he
  let μ := B.bill p (h ∘ f)
  have hs := hf.nonexp (F := h) fun a b => by simpa using hh.dist_le_mul a b
  have ha : Admissible g ρ (h ∘ f) := ⟨he, r,hs⟩
  have v := GridBounds.solvent hp ha
  have : IsFiniteMeasure μ := v.bill B hB hρ
  have home := hp.reg.cover.isLocalHomeomorph
  let d i := (h ∘ f) ∘ (s i).c
  let weight i := B.faceJ false 1 (d i)
  have thick i : Thick (d i) :=
    LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_patch
      ((ha.lip hp (s i).c).mono (s i).sub)
  have defw i : weight i = ∫ z in patch, shine B false 1 (d i) z :=
    (shine_face hB false good_one (thick i)).symm
  have nn i : 0 ≤ weight i :=
    (defw i).symm ▸ shine_mass_nn hB false good_one (thick i) (Subset.refl _)
  have mass i {t} (ht : MeasurableSet t) (ht' : t ⊆ patch) (eq : t =ᵐ[volume] patch) :
      μ ((p ∘ (s i).c) '' t) = ENNReal.ofReal (weight i) := by
    rw [v.hasBill B hB hρ _ t (ht'.trans (s i).sub) ht ((s i).inj.mono ht'),
      Measure.restrict_congr_set eq, defw,
      shine_ofReal (g := 1) hB false good_one (thick i) (Subset.refl _)]
    simp [Form.cost,shine,d, Pi.one_def]
  let k := ⋃ i, (s i).printSet
  have km : MeasurableSet k :=
    MeasurableSet.iUnion fun i => (Stamp.compact_print home _).measurableSet
  have pack : μ k = ∑' i, ENNReal.ofReal (weight i) := by
    apply le_antisymm
    · exact (measure_iUnion_le ..).trans_eq (tsum_congr fun i =>
        mass i measurableSet_patch (Subset.refl _) (Filter.EventuallyEq.refl ..))
    · have : μ (⋃ i, (s i).center) ≤ μ k :=
        measure_mono (iUnion_mono fun i => (s i).subcenter)
      rw [measure_iUnion hd (fun i => (Stamp.open_center home _).measurableSet)] at this
      exact (tsum_congr fun i => mass i isOpen_interior.measurableSet interior_subset
        interior_ae_patch).symm.trans_le this
  have kr : (μ k).toReal = ∑' i, weight i := by
    let := Fintype.ofFinite ι
    rw [pack, tsum_fintype, tsum_fintype, ENNReal.toReal_sum (by simp)]
    simp [nn]
  change |(μ univ).toReal - ∑' i, weight i| ≤ ε
  rw [← kr, ← measure_add_measure_compl km, ENNReal.toReal_add (measure_ne_top μ _)
    (measure_ne_top μ _), add_sub_cancel_left, abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_le_of_le_ofReal hε.le ((v.bill_le B hB hρ r hs _).trans gap.le)

theorem FiniteCostEstimates.of_prerequisites [Lub] [GridBounds.{u}] [GridBounds.{v}] [CuspComparison.{u}] [CuspComparison.{v}] :
    FiniteCostEstimates.{u,v} where
  pieces := by
    intro S _ _ _ _ _ T _ _ _ g p hp X _ _ _ _ ρ f hf ε hε
    have := hp.reg.base_connected
    obtain ⟨r,hr⟩ := hf.span
    have := (Lub.sound hp).wallet r
    have : IsFiniteMeasure ((2 : ℝ≥0∞) • r.wallet g) :=
      ⟨ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)⟩
    obtain ⟨ι,fin,s,hd,gap⟩ := Stamp.pack hp.reg.cover.isLocalHomeomorph hp.reg.surj
      ((2 : ℝ≥0∞) • r.wallet g) (ENNReal.ofReal_pos.mpr hε)
    refine ⟨ι,fin,_,?_, enough_quilt.{u,u} hp hr s hd hε gap,
      enough_quilt.{u,v} hp hr s hd hε gap⟩
    exact fun i => LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_patch
      ((hf.lip hp (s i).c).mono (s i).sub)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
