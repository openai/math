module

public import OAI.NumberTheory.Langlands.RestrictedProduct.Boxes
import Mathlib.Probability.ProductMeasure

/-!
# Existence of restricted product measure

On sufficiently large stages we can take an ordinary product: finitely
many unrestricted σ-finite factors times the probability product for all
remaining (restricted) factors. Consistency follows by uniqueness on boxes.
-/

public section

noncomputable section

open Filter Set Topology TopologicalSpace MeasureTheory
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.RestrictedProduct
open scoped _root_.RestrictedProduct

variable {ι : Type*} {R : ι → Type*} {A : (i : ι) → Set (R i)}

local notation "P" => Πʳ i, [R i, A i]

theorem tprod_subtype_mul_compl_of_cofinite {M : Type*} [CommMonoid M] [TopologicalSpace M]
    {f : ι → M} (hf : ∀ᶠ i in cofinite, f i = 1) (p : ι → Prop) :
    (∏' i : {i // p i}, f i) * (∏' i : {i // ¬p i}, f i) = ∏' i, f i := by
  classical
  obtain ⟨S, hS⟩ := exists_finset_of_cofinite hf
  have h (q : ι → Prop) [DecidablePred q] :
      (∏' i : {i // q i}, f i) = ∏ i ∈ S with q i, f i := by
    rw [← Finset.prod_subtype_eq_prod_filter]
    exact tprod_eq_prod fun i hi => hS i (mt Finset.mem_subtype.mpr hi)
  rw [h p, h, tprod_eq_prod hS]
  exact Finset.prod_filter_mul_prod_filter_not _ _ _

variable [Countable ι] [∀ i, TopologicalSpace (R i)] [∀ i, MeasurableSpace (R i)]
  [∀ i, BorelSpace (R i)] [∀ i, SecondCountableTopology (R i)]
  {μ : (i : ι) → Measure (R i)} [∀ i, SigmaFinite (μ i)]

private theorem exists_of_prob (hA : ∀ i, IsOpen (A i))
    (hμ : ∀ᶠ i in cofinite, μ i (A i) = 1)
    (hp : ∀ᶠ i in cofinite, IsProbabilityMeasure (μ i)) :
    ∃ ν, IsProductMeasure A μ ν := by
  classical
  obtain ⟨S, hS⟩ := exists_finset_of_cofinite hp
  let e := MeasurableEquiv.piEquivPiSubtypeProd R (· ∈ S)
  have emb := e.measurableEmbedding.comp (measurableEmbedding_coe hA)
  have (i : {i // i ∉ S}) : IsProbabilityMeasure (μ i) := hS i i.property
  let ν₁ := Measure.pi (fun i : S => μ i)
  let ν₂ := Measure.infinitePi (fun i : {i // i ∉ S} => μ i)
  refine ⟨(ν₁.prod ν₂).comap (e ∘ DFunLike.coe), fun s ms hs => ?_⟩
  rw [emb.comap_apply, image_comp, ← box, image_box _ hs]
  let s₁ := fun i : S => s i
  let s₂ := fun i : {i // i ∉ S} => s i
  have he : e '' univ.pi s = univ.pi s₁ ×ˢ univ.pi s₂ := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [e.injective.mem_set_image]
    constructor
    · exact fun h => ⟨(fun i _ => h i trivial), (fun i _ => h i trivial)⟩
    · rintro ⟨h₁, h₂⟩ i -
      by_cases hi : i ∈ S
      · exact h₁ ⟨i, hi⟩ trivial
      · exact h₂ ⟨i, hi⟩ trivial
  unfold ν₁ ν₂
  rw [he, Measure.prod_prod, Measure.pi_pi,
    Measure.infinitePi_pi_univ (t := s₂) _ (fun i => ms i), ← tprod_fintype (L := .unconditional _)]
  refine tprod_subtype_mul_compl_of_cofinite (f := fun i => μ i (s i)) ?_ (· ∈ S)
  filter_upwards [hμ, hs] with i hi hi'
  rw [hi', hi]

private theorem exists_limit_measure {I X : Type*} [Nonempty I] [SemilatticeSup I]
    [MeasurableSpace X] {m : I → Measure X} (hm : Monotone m) :
    ∃ ν : Measure X, ∀ U, MeasurableSet U → ν U = ⨆ i, m i U := by
  refine ⟨Measure.ofMeasurable (fun U _ => ⨆ i, m i U) (by simp) ?_, Measure.ofMeasurable_apply⟩
  intro U hU hd
  simp_rw [measure_iUnion hd hU, ENNReal.tsum_eq_iSup_sum]
  rw [iSup_comm]
  refine iSup_congr (fun S => iSup_eq_of_tendsto ?_ ?_)
  · exact fun _ _ hij => Finset.sum_le_sum (fun _ _ => hm hij _)
  · exact tendsto_finsetSum _ (fun _ _ => tendsto_atTop_iSup (fun _ _ hij => hm hij _))

/-- Restricted product measure assigns to each restricted rectangle the product
of the masses. -/
theorem isProductMeasure (hA : ∀ i, IsOpen (A i))
    (hμ : ∀ᶠ i in cofinite, μ i (A i) = 1) :
    IsProductMeasure A μ (measure A μ) := by
  classical
  have ms S := measurable_stageAt (fun i => (hA i).measurableSet) S
  let m (S : Finset ι) (i : ι) := (μ i).restrict (stageAt A S i)
  have hp S : ∀ᶠ i in cofinite, IsProbabilityMeasure (m S i) := by
    filter_upwards [eventually_stageAt A S, hμ] with i hi hi'
    constructor
    simp [m, hi, hi']
  have ha S : ∀ᶠ i in cofinite, m S i (A i) = 1 := by
    filter_upwards [eventually_stageAt A S, hμ] with i hi hi'
    simp [m, hi, hi']
  choose ν hν using fun S => exists_of_prob hA (ha S) (hp S)
  have mono : Monotone ν := by
    intro S T hST
    have eq : (fun i => (m T i).restrict (stageAt A S i)) = m S := by
      funext i
      refine Measure.restrict_restrict_of_subset ?_
      by_cases hi : i ∈ T
      · rw [stageAt_mem hi]; exact subset_univ _
      · rw [stageAt_notMem hi, stageAt_notMem (show i ∉ S from mt (@hST i) hi)]
    have h := (hν T).restrict_box (ms S) (eventually_stageAt A S)
    rw [eq] at h
    rw [(hν S).unique hA (ha S) h]
    exact Measure.restrict_le_self
  obtain ⟨τ, hτ⟩ := exists_limit_measure mono
  refine isProductMeasure_of_exists _ _ ⟨τ, fun s ms' hs => ?_⟩
  rw [← box, hτ _ (measurable_box ms'), box]
  apply iSup_eq_of_tendsto (fun _ _ h => mono h _)
  obtain ⟨S, hS⟩ := exists_finset_of_cofinite hs
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop S] with T hT
  rw [hν T s ms' hs]
  refine tprod_congr (fun i => ?_)
  have sub : s i ⊆ stageAt A T i := by
    by_cases hi : i ∈ T
    · rw [stageAt_mem hi]; exact subset_univ _
    · rw [stageAt_notMem hi, hS i (mt (@hT i) hi)]
  dsimp only [m]
  rw [Measure.restrict_apply (ms' i), inter_eq_self_of_subset_left sub]

end OAI.NumberTheory.Langlands.RestrictedProduct
