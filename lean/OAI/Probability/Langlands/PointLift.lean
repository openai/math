module

public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.Topology.Bases
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Pointwise liftings

On a countably generated measurable space with a σ-finite measure,
we can reevaluate essentially bounded variables pointwise and
multiplicatively. For Paper 9 X4, to work pointwise with the local CAT
spaces. We only supply the needed weak form of lifting, as an ultrafilter
at each point which respects sets individually almost everywhere.

-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands

open Filter MeasureTheory MeasurableSpace

/-- Point lifting via ultrafilters. -/
structure PointLift {α : Type*} [MeasurableSpace α] (μ : Measure α) where
  atPoint : α → Ultrafilter α
  le_ae (x) : atPoint x ≤ (ae μ : Filter α)
  respects {s} (hs : MeasurableSet s) : ∀ᵐ x ∂μ, s ∈ atPoint x ↔ x ∈ s

namespace PointLift

universe u

/-- Existence on a countably generated measurable space. -/
class API : Prop where
  nonempty {α : Type u} [MeasurableSpace α] [CountablyGenerated α]
    (μ : Measure α) [SigmaFinite μ] [NeZero μ] : Nonempty (PointLift μ)

export API (nonempty)

open Topology Set

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} (L : PointLift μ)

instance : CoeFun (PointLift μ) (fun _ => α → Ultrafilter α) := ⟨atPoint⟩

theorem respects' {s} (hs : NullMeasurableSet s μ) :
    ∀ᵐ x ∂μ, s ∈ L x ↔ x ∈ s := by
  obtain ⟨t,_,ht,e⟩ := hs.exists_measurable_superset_ae_eq
  filter_upwards [L.respects ht,eventuallyEqSet_iff.mp e] with x h k
  exact (eventually_congr (e.symm.filter_mono (L.le_ae x)).mem_iff).trans (h.trans k)

theorem ae_tendsto {β : Type*} [TopologicalSpace β] [SecondCountableTopology β]
    [MeasurableSpace β] [OpensMeasurableSpace β]
    {f : α → β} (hf : AEMeasurable f μ) :
    ∀ᵐ x ∂μ, Tendsto f (L x) (𝓝 (f x)) := by
  obtain ⟨b,hc,_,hb⟩ := TopologicalSpace.exists_countable_basis β
  have := hc.to_subtype
  have h : ∀ᵐ x ∂μ, ∀ s : b, f ⁻¹' s.val ∈ L x ↔ f x ∈ s.val :=
    ae_all_iff.mpr fun s =>
      L.respects' (hf.nullMeasurableSet_preimage (hb.isOpen s.prop).measurableSet)
  filter_upwards [h] with x hx s hs
  obtain ⟨u,hu,hm,hsub⟩ := hb.mem_nhds_iff.mp hs
  exact mem_of_superset (mem_map.mpr ((hx ⟨u,hu⟩).mpr hm)) hsub

end PointLift

end OAI.Probability.Langlands
