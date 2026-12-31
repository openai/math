module

public import OAI.NumberTheory.Langlands.MGL.Diagram
public import OAI.NumberTheory.Langlands.MGL.UnipQ
public import OAI.MeasureTheory.Langlands.IntegralEquiv
import OAI.NumberTheory.Langlands.HaarTransform
import OAI.Topology.Langlands.SubgroupSecondCountable
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Substitution via contragredient

The contragredient preserves Haar on GL; following by left multiplication by
the long element we obtain a measure-preserving transform of N\GL.
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped NNReal

namespace OAI.NumberTheory.Langlands

lemma haarPreserving_of_involutive
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] {f : G → G}
    (hc : Continuous f) (hm : ∀ x y, f (x*y) = f x * f y) (hi : Function.Involutive f) :
    MeasurePreserving f μ μ := by
  refine ⟨hc.measurable, ?_⟩
  let e : G ≃* G := ⟨⟨f,f,hi,hi⟩, hm⟩
  have : (μ.map f).IsHaarMeasure := e.isHaarMeasure_map μ hc hc
  have h : μ.map f ≤ μ ∨ μ ≤ μ.map f := by
    rw [(μ.map f).isMulLeftInvariant_eq_smul μ]
    have mono {a b : ℝ≥0} (hab : a ≤ b) : a • μ ≤ b • μ :=
      fun s => mul_le_mul_left (ENNReal.coe_le_coe.mpr hab) (μ s)
    rcases le_total ((μ.map f).haarScalarFactor μ) 1 with h | h
    · left; exact (mono h).trans (one_smul _ _).le
    · right; exact (one_smul _ _).ge.trans (mono h)
  have he : (μ.map f).map f = μ := by
    rw [map_map hc.measurable hc.measurable, hi.comp_self, Measure.map_id]
  rcases h with h | h
  · exact h.antisymm (he.ge.trans (Measure.map_mono h hc.measurable))
  · exact ((Measure.map_mono h hc.measurable).trans he.le).antisymm h

namespace MGL

open MeasureTheory.Langlands

section

variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [T2Space R] [LocallyCompactSpace R] [SecondCountableTopology R]
  [MeasurableSpace R] [BorelSpace R] {n : ℕ}

lemma measurePreserving_contragredient (μ : Measure (MGL n R)) [μ.IsHaarMeasure] :
    MeasurePreserving contragredient μ μ :=
  haarPreserving_of_involutive μ continuous_contragredient (map_mul _)
    contragredient_contragredient

lemma unipQ_tilde {μ ν : Measure (MGL n R)} [μ.IsHaarMeasure]
    {du : Measure (unip n R)} [du.IsHaarMeasure]
    (hq : IsQHaar (unip n R).subtype du μ ν)
    {E : Type*} [TopologicalSpace E] [SMul ℝ≥0 E] {F : MGL n R → E}
    (hm : StronglyMeasurable F) (he : QEquivariant (unip n R).subtype F) :
    IntegralEquiv ν (fun x => F (long n R * contragredient x)) ν F := by
  have hp : MeasurePreserving (fun x => long n R * contragredient x) μ μ :=
    (measurePreserving_mul_left μ _).comp (measurePreserving_contragredient μ)
  let r (u : unip n R) : unip n R :=
    ⟨diagram u.val, (diagram_mem_unip _).mpr u.property⟩
  have hr : MeasurePreserving r du du := by
    refine haarPreserving_of_involutive _ ?_ (fun x y => Subtype.ext (map_mul diagram _ _))
      fun x => Subtype.ext (diagram_diagram _)
    simp only [r, diagram_apply]
    fun_prop
  have hi : Topology.IsClosedEmbedding (unip n R).subtype :=
    isClosed_unip.isClosedEmbedding_subtypeVal
  refine (hq.subst (hq.map_preserving hi.continuous.measurable hp hr ?_)
    hi hp.measurable hm he).symm
  intro x g
  rw [map_mul, ← mul_assoc, long_mul_contragredient, mul_assoc]
  rfl

end

lemma unipLocalQ_tilde {K : Type} [NontriviallyNormedField K] [LocalFld K]
    [MeasurableSpace K] [BorelSpace K] {n : ℕ}
    {E : Type*} [TopologicalSpace E] [SMul ℝ≥0 E] {F : MGL n K → E}
    (hm : StronglyMeasurable F) (he : QEquivariant (unip n K).subtype F) :
    IntegralEquiv (unipLocalQ n K) (fun x => F (long n K * contragredient x))
      (unipLocalQ n K) F :=
  unipQ_tilde (isQHaar_qHaar isClosed_unip.isClosedEmbedding_subtypeVal _ _) hm he

end MGL
end OAI.NumberTheory.Langlands
