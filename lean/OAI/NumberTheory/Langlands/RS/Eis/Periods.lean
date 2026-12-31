module

public import OAI.NumberTheory.Langlands.UnipPeriodAPI
public import OAI.NumberTheory.Langlands.HaarDiscrete
import OAI.NumberTheory.Langlands.AdelicRational
import OAI.NumberTheory.Langlands.FastGL

/-!
# Quotient-Haar period packages for adelic unipotent groups

We track compactness/invariance of a period, along with measure
normalization as quotient Haar, through binary products.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.RS

open _root_.MeasureTheory Filter Topology MGL

namespace Eis

open MeasureTheory.Langlands

open Measure

variable {G Γ : Type*} [Group Γ] [Group G] [TopologicalSpace G] [MeasurableSpace G]

structure Period (i : Γ →* G) (dg ν : Measure G) : Prop extends IsPeriod i.range ν where
  emb : DiscreteEmbedding i
  quotient : IsDQHaar i dg ν

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [BorelSpace G]

private lemma right {i : Γ →* G} {dg ν : Measure G} [IsHaarMeasure dg]
    (hi : DiscreteEmbedding i) (h : IsDQHaar i dg ν) [IsProbabilityMeasure ν]
    {f : G → ℂ} (hf : Continuous f) (he : LeftPeriodic i.range f) (y : G) :
    ∫ g, f (g * y) ∂ν = ∫ g, f g ∂ν := by
  have mod : modularCharacter y = 1 := by
    have k := (h.right hi (f := fun _ => (1:ℝ)) stronglyMeasurable_const
      (fun _ _ => rfl) y).integral_eq
    ext
    simpa [NNReal.smul_def] using k.symm
  simpa only [mod, one_smul] using
    (h.right hi hf.stronglyMeasurable (fun x => he _ ⟨x,rfl⟩) y).integral_eq

lemma Period.prod {H Δ : Type*} [Group Δ] [Group H] [TopologicalSpace H]
    [MeasurableSpace H] [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
    [SecondCountableTopology H] [BorelSpace H]
    {i : Γ →* G} {j : Δ →* H}
    {dg ν : Measure G} [IsHaarMeasure dg] {dh μ : Measure H} [IsHaarMeasure dh]
    (h : Period i dg ν) (k : Period j dh μ) :
    Period (i.prodMap j) (dg.prod dh) (ν.prod μ) := by
  have := h.prob
  have := k.prob
  have emb : DiscreteEmbedding (i.prodMap j) := by
    let : TopologicalSpace Γ := ⊥
    let : TopologicalSpace Δ := ⊥
    have : DiscreteTopology Γ := ⟨rfl⟩
    have : DiscreteTopology Δ := ⟨rfl⟩
    exact .of_isEmbedding (h.emb.isEmbedding.prodMap k.emb.isEmbedding)
  have q : IsDQHaar (i.prodMap j) (dg.prod dh) (ν.prod μ) := by
    have := h.emb.countable
    have := k.emb.countable
    let : MeasurableSpace Γ := ⊤
    let : MeasurableSpace Δ := ⊤
    have ct : (count : Measure Γ).prod (count : Measure Δ) = count := by
      refine Measure.ext_of_singleton fun ⟨x,y⟩ => ?_
      rw [count_singleton, ← Set.singleton_prod_singleton, prod_prod]
      simp
    apply IsQHaar.isDQHaar
    rw [← ct]
    exact h.quotient.isQHaar.prod k.quotient.isQHaar
      (measurable_of_countable _) (measurable_of_countable _)
  refine {
    emb := emb
    quotient := q
    prob := by infer_instance
    reps := ?_
    invariant := right emb q
  }
  obtain ⟨X,hX,hx⟩ := h.reps
  obtain ⟨Y,hY,hy⟩ := k.reps
  refine ⟨_, hX.prod hY, fun ⟨g,t⟩ => ?_⟩
  obtain ⟨_,⟨x,rfl⟩,xg⟩ := hx g
  obtain ⟨_,⟨y,rfl⟩,yt⟩ := hy t
  exact ⟨_, ⟨(x,y),rfl⟩, xg, yt⟩

open scoped FastGL

variable (n : ℕ) (F : Type) [Field F] [NumberField F]
local notation "N" => unip n (Adele F)

abbrev unr : unip n F →* N :=
  (Blocks.ones n).unipotentRat F
abbrev dn : Measure N := unipHaar n (Adele.haar F)

/- Shortcuts for unfolding. -/
scoped instance : T2Space N := inferInstance
scoped instance : IsTopologicalGroup N := inferInstance
scoped instance : LocallyCompactSpace N := inferInstance
scoped instance : SecondCountableTopology N :=
  Topology.IsEmbedding.secondCountableTopology .subtypeVal
scoped instance : SigmaCompactSpace N := inferInstance
scoped instance : BorelSpace N := inferInstance
scoped instance : IsHaarMeasure (dn n F) := inferInstance
scoped instance : SFinite (unipDHaar n F) := inferInstance

lemma period [HaveUnipotentDHaar F] : Period (unr n F) (dn n F) (unipDHaar n F) where
  toIsPeriod := Blocks.isPeriod_unipotent ..
  emb := discreteEmbedding_unip ..
  quotient := isDQHaar_dQHaar (discreteEmbedding_unip n F) _

end Eis

end OAI.NumberTheory.Langlands.RS
