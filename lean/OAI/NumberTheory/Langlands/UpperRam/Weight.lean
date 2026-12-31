module

public import OAI.NumberTheory.Langlands.UpperRam.WildMeasure
import OAI.MeasureTheory.Langlands.FiniteHaarProbability

/-!
# Finite atoms of wild measure
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace UpperRam

open MeasureTheory.Langlands

open _root_.MeasureTheory Set Topology WeilDegree
open scoped ENNReal

variable {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]
  [MeasurableSpace W] [BorelSpace W] [T2Space W] [SecondCountableTopology W]
  [LocallyCompactSpace W] [UpperRam W]
  {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]

omit [TopologicalSpace G] [DiscreteTopology G] [Finite G] in
def weight (g : G) (S : Subgroup G) : ℝ≥0∞ :=
  ENNReal.ofReal ((S : Set G).indicator (fun _ => (Nat.card S : ℝ)⁻¹) g)

private lemma atom [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
    (g : G) (S : Subgroup G) : subHaar S {g} = weight g S := by
  rw [subHaar_eq, Measure.map_apply measurable_subtype_coe (measurableSet_singleton _),weight]
  by_cases h : g ∈ S
  · rw [indicator_of_mem h,show (Subtype.val : S → G) ⁻¹' {g} = {⟨g,h⟩} from by ext; simp [Subtype.ext_iff],
      ← haarProb_real_singleton (⟨g,h⟩ : S), ofReal_measureReal (measure_ne_top _ _)]
  · rw [indicator_of_notMem h,
      show (Subtype.val : S → G) ⁻¹' {g} = ∅ from eq_empty_iff_forall_notMem.mpr
        fun x (hx : x.val = g) => h (hx ▸ x.prop), measure_empty, ENNReal.ofReal_zero]

lemma weight_formula (f : W →ₜ* G) (S : ℝ → Subgroup G)
    (h : ∀ r, (ram r).map f.toMonoidHom = S r) (g : G) :
    (subHaar (inertia W) + wildMeasure W : Measure W) (f ⁻¹' {g}) =
      weight g (S 0) + ∫⁻ r in Ioi 0, weight g (S r) := by
  borelize G
  have ha (r : ℝ) : subHaar (ram r) (f ⁻¹' {g}) = weight g (S r) := by
    rw [← Measure.map_apply (map_continuous f).measurable (measurableSet_singleton _),
      map_subHaar _ (compact_ram W r),h,atom]
  rw [Measure.add_apply,wildMeasure_apply _ ((map_continuous _).measurable (measurableSet_singleton _)),
    ← ram_zero]
  simp_rw [ha]

end OAI.NumberTheory.Langlands.UpperRam
