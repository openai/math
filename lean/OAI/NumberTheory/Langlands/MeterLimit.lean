module

public import OAI.MeasureTheory.Langlands.Continuity
public import OAI.NumberTheory.Langlands.Meter.Cell
public import OAI.NumberTheory.Langlands.RankLimit
import OAI.NumberTheory.Langlands.Meter.Extend
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Limits of meters
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal

variable {I : Type*} {U : UFrame I} {L : I → Type*} {c : I → ℝ}
  [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)] [∀ i, Ranked (L i)]
  {M : Type*} [Lattice M] [BoundedOrder M] [Ranked M]
  {S : Type*} [MeasurableSpace S] [TopologicalSpace S] [BorelSpace S]

/-- Bundle the meter measure. -/
def Meter.finiteMeasure (m : Meter M S) : FiniteMeasure S :=
  ⟨m.measure, inferInstance⟩

namespace RankLimit

open MeasureTheory.Langlands

/-- Convergence to a limit meter. The measure convergence clause is included
for convenience, in order to have all consequences of weak convergence directly. -/
structure IsMeterLimit (p : RankLimit U L c M) (w : ∀ i, Meter (L i) S)
    (m : Meter M S) : Prop where
  tendsto : Tendsto (fun i ↦ (c i).toNNReal • (w i).finiteMeasure)
    U.f (𝓝 m.finiteMeasure)
  cell_eq {s} (hs : MeasurableSet s) (hc : m.measure (frontier s) = 0) :
    m.cell s = p (fun i ↦ (w i).cell s)

variable (p : RankLimit U L c M) (w : ∀ i, Meter (L i) S)


omit [TopologicalSpace S] [BorelSpace S] in
theorem tendsto_cell_mass {s} (hs : MeasurableSet s) :
    Tendsto (fun i ↦ (((c i).toNNReal • (w i).finiteMeasure : FiniteMeasure S) :
      Measure S).real s) U.f (𝓝 (rk (p (fun i ↦ (w i).cell s)) - rk (⊥ : M))) := by
  have h := (p.tendsto_rk (fun i ↦ (w i).cell s)).sub (p.tendsto_rk ⊥)
  rw [map_bot p] at h
  apply h.congr'
  filter_upwards [p.nonneg] with i hi
  rw [← mul_sub, Pi.bot_apply, ← (w i).measureReal_apply hs,
    FiniteMeasure.toMeasure_smul, measureReal_nnreal_smul_apply,
    Real.coe_toNNReal _ hi]
  rfl

variable [PseudoMetrizableSpace S]

theorem exists_meterLimit_of_tendsto [RankCC M] {μ : FiniteMeasure S}
    (h : Tendsto (fun i ↦ (c i).toNNReal • (w i).finiteMeasure) U.f (𝓝 μ)) :
    ∃ m, p.IsMeterLimit w m ∧ m.finiteMeasure = μ := by
  have bot : p (fun i ↦ (w i).cell ∅) = ⊥ := by
    simp only [Meter.cell_empty]; exact map_bot p
  have top : p (fun i ↦ (w i).cell univ) = ⊤ := by
    simp only [Meter.cell_univ]; exact map_top p
  refine (Meter.exists_of_algebra (μ : Measure S)
    (continuityAlg.alg _) (continuityAlg.gen μ) (fun s ↦ p (fun i ↦ (w i).cell s)) bot top
    ?_ ?_ ?_).imp ?_
  · intro s t hs ht
    rw [← InfHomClass.map_inf]
    exact congrArg p (funext fun i ↦ (w i).cell_inter hs.1 ht.1)
  · intro s t hs ht
    rw [← SupHomClass.map_sup]
    exact congrArg p (funext fun i ↦ (w i).cell_union hs.1 ht.1)
  · intro s hs
    exact tendsto_nhds_unique ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (continuityAlg.tendsto h hs)) (p.tendsto_cell_mass w hs.1)

  · rintro m ⟨hm,he⟩
    have hf : m.finiteMeasure = μ := Subtype.ext hm
    exact ⟨⟨hf.symm ▸ h, fun hs hc ↦ he _ ⟨hs,hm ▸ hc⟩⟩, hf⟩

variable {p w}

theorem IsMeterLimit.unique {m n : Meter M S} (h : p.IsMeterLimit w m)
    (k : p.IsMeterLimit w n) : m = n := by
  have e : m.measure = n.measure :=
    congrArg FiniteMeasure.toMeasure (tendsto_nhds_unique h.tendsto k.tendsto)
  have aux s (hs : s ∈ continuityAlg m.measure) : m.cell s = n.cell s := by
    rw [h.cell_eq hs.1 hs.2, k.cell_eq hs.1 (e ▸ hs.2)]
  exact Meter.ext_of_generateFrom (continuityAlg.gen m.measure)
    fun s hs ↦ ⟨aux s hs, aux _ ((continuityAlg.alg _).compl_mem hs)⟩

variable (p w)

omit [PseudoMetrizableSpace S] [TopologicalSpace S] [BorelSpace S] in
include p in
theorem tendsto_mass :
    Tendsto (fun i ↦ ((c i).toNNReal • (w i).finiteMeasure).mass)
      U.f (𝓝 (rk (⊤ : M) - rk (⊥ : M)).toNNReal) := by
  have h := p.tendsto_cell_mass w MeasurableSet.univ
  simp only [Meter.cell_univ] at h
  rw [show p (fun _ ↦ ⊤) = ⊤ from map_top p] at h
  rw [← NNReal.tendsto_coe, Real.coe_toNNReal _ (sub_nonneg.mpr (rk_mono bot_le))]
  exact h

theorem exists_meterLimit [CompactSpace S] [T2Space S] [RankCC M] :
    ∃ m, p.IsMeterLimit w m := by
  let ν (i) := (c i).toNNReal • (w i).finiteMeasure
  obtain ⟨r,hr⟩ := exists_gt (rk (⊤ : M) - rk (⊥ : M)).toNNReal
  obtain ⟨μ,-,hμ⟩ := (isCompact_setOfPred_finiteMeasure_le_of_compactSpace S r).ultrafilter_le_nhds
    (U.ultra.map ν) (le_principal_iff.mpr ((p.tendsto_mass w).eventually (ge_mem_nhds hr)))
  exact (p.exists_meterLimit_of_tendsto w (μ := μ) hμ).imp fun _ h ↦ h.1

omit [PseudoMetrizableSpace S] in
theorem IsMeterLimit.map {p : RankLimit U L c M} {w : ∀ i, Meter (L i) S} {m : Meter M S}
    (h : p.IsMeterLimit w m)
    {T : Type*} [MeasurableSpace T] [TopologicalSpace T] [BorelSpace T] {f : S → T}
    (hf : Continuous f) :
    p.IsMeterLimit (fun i ↦ (w i).map f hf.measurable) (m.map f hf.measurable) where
  tendsto := by
    have h := (FiniteMeasure.continuous_map hf).continuousAt.tendsto.comp h.tendsto
    simp only [Function.comp_def, FiniteMeasure.map_smul _ hf.measurable.aemeasurable] at h
    exact h
  cell_eq hs hc := by
    rw [Meter.measure_map] at hc
    have he := continuityAlg.preimage _ hf hf.measurable ⟨hs,hc⟩
    simp only [Meter.cell_map _ hs]
    exact h.cell_eq he.1 he.2

end RankLimit

end OAI.NumberTheory.Langlands
