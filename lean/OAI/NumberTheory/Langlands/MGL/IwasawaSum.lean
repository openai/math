module

public import OAI.NumberTheory.Langlands.LocalIwasawaIntegral
public import OAI.NumberTheory.Langlands.Uniformizer
public import Mathlib.Topology.LocallyConstant.Basic

import OAI.NumberTheory.Langlands.MaxK
import OAI.NumberTheory.Langlands.HaarBasic
import OAI.MeasureTheory.Langlands.HaarProb
import OAI.MeasureTheory.Langlands.QuotientHaarExistence
import OAI.NumberTheory.Langlands.ParabolicTop

/-!
# Iwasawa integration by valuation tuples

For the quotient by the upper unipotent in the ultrametric case, absorb
diagonal units into the maximal compact and sum over valuations.
We deduce an integration criterion for functions invariant on the right by
an open subgroup.

Usage with any quotient measure:

```
obtain ⟨da, hda, ha⟩ := exists_diag_measure (K := K) (n := n)
obtain ⟨c, h⟩ := exists_borel_uak du da dk dg
-- h.pos_c : 0 < c
-- ...
exact iwasawa_sum h ha hq he hl hs
```

For canonical quotient and right spherical input see also `qHaar_spherical`.
-/

@[expose] public section

noncomputable section

open MeasureTheory MeasureTheory.Measure

namespace OAI.NumberTheory.Langlands.MGL

open MeasureTheory.Langlands

variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K]
  [IsUltrametricDist K]

variable (K) in
/-- Diagonal entries at valuation tuple `z`. -/
def unifTuple (z : Fin n → ℤ) : Fin n → Kˣ := fun i ↦ uniformizer K ^ z i

def ordTuple (a : Fin n → Kˣ) : Fin n → ℤ := fun i ↦ ordInt (a i : K)

@[simp]
lemma ordTuple_unifTuple (z : Fin n → ℤ) : ordTuple (unifTuple K z) = z := by
  funext i
  simp [ordTuple, unifTuple, ordInt_zpow]

lemma norm_unifTuple (a : Fin n → Kˣ) (i : Fin n) :
    ‖(unifTuple K (ordTuple a) i : K)‖ = ‖(a i : K)‖ := by
  unfold unifTuple ordTuple
  rw [Units.val_zpow_eq_zpow_val, norm_zpow]
  exact ((isUnif_uniformizer K).norm_eq_zpow (a i).ne_zero).symm

lemma borelDelta_unifTuple (a : Fin n → Kˣ) :
    borelDelta (unifTuple K (ordTuple a)) = borelDelta a := by
  simp [borelDelta_apply, uvol_eq_modulus, coe_modulus, norm_unifTuple]

lemma continuous_ordTuple : Continuous (ordTuple : (Fin n → Kˣ) → _) :=
  continuous_pi fun i ↦ (ordHom K).continuous.comp (continuous_apply i)

lemma ordTuple_mul (a b : Fin n → Kˣ) : ordTuple (a * b) = ordTuple a + ordTuple b :=
  funext fun i ↦ ordInt_mul (a i).ne_zero (b i).ne_zero

lemma ordTuple_eq_zero (a : Fin n → Kˣ) :
    ordTuple a = 0 ↔ ∀ i, ‖(a i : K)‖ = 1 := by
  rw [funext_iff]
  exact forall_congr' fun i ↦ by
    rw [← ord_eq_zero, ← coe_ordInt (a i).ne_zero, ← WithTop.coe_zero, WithTop.coe_eq_coe]
    rfl

variable [MeasurableSpace K] [BorelSpace K]
  {da : Measure (Fin n → Kˣ)} [IsHaarMeasure da]

lemma preserving_ordTuple (ha : da {a | ∀ i, ‖(a i : K)‖ = 1} = 1) :
    MeasurePreserving ordTuple da count := by
  have hm := continuous_ordTuple (n := n) (K := K) |>.measurable
  refine ⟨hm, ext_of_singleton (fun z ↦ ?_)⟩
  rw [map_apply hm (measurableSet_singleton _), count_singleton,
    ← measure_preimage_mul da (unifTuple K z), ← ha]
  congr 1
  ext a
  simp [ordTuple_mul, ordTuple_eq_zero]

variable {dk : Measure (maxK n K)} [IsHaarMeasure dk]
  {du : Measure (unip n K)} [IsHaarMeasure du]
  {dg ν : Measure (MGL n K)} {c : ℝ}
  (H : IsUAK (unip n K).subtype diag Subtype.val borelDelta du da dk dg c)
  (ha : da {a | ∀ i, ‖(a i : K)‖ = 1} = 1)
  (hq : IsQHaar (unip n K).subtype du dg ν)

include H ha hq

theorem iwasawa_count {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : MGL n K → E} (hf : StronglyMeasurable f)
    (he : ∀ (u : unip n K) g, f (u.val * g) = f g) :
    IntegralEquiv ν f (dk.prod count)
      (fun p ↦ (c * (borelDelta (unifTuple K p.2))⁻¹) • f (diag (unifTuple K p.2) * p.1.val)) := by
  let v (a) : maxK n K := ⟨diag ((unifTuple K (ordTuple a))⁻¹ * a), by
    rw [diag_mem_maxK]
    intro i
    rw [Pi.mul_apply, Pi.inv_apply, Units.val_mul, Units.val_inv_eq_inv_val, norm_mul,
      norm_inv, norm_unifTuple, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (a i).ne_zero)]⟩
  have ht : Continuous (unifTuple K (n := n)) := continuous_of_discreteTopology
  have hv : Measurable v :=
    (continuous_diag.comp (((ht.comp continuous_ordTuple).inv).mul
      continuous_id')).measurable.subtype_mk
  have mp : MeasurePreserving (fun p ↦ (v p.2 * p.1, ordTuple p.2))
      (dk.prod da) (dk.prod count) :=
    measurePreserving_swap.comp (((preserving_ordTuple ha).skew_product
      (g := fun a k ↦ v a * k) ((hv.comp measurable_fst).mul measurable_snd)
      (Filter.Eventually.of_forall fun a ↦ map_mul_left_eq_self dk _)).comp
      measurePreserving_swap)
  refine (H.equiv_quot hq hf (qEquivariant_iff.mpr he)).trans
    (((IntegralEquiv.measurePreserving mp ?_).congr_right ?_).symm)
  · exact ((measurable_const.mul
        ((continuous_borelDelta.comp ht).measurable.comp measurable_snd).inv).stronglyMeasurable.smul
      (hf.comp_measurable (((continuous_diag.comp ht).measurable.comp measurable_snd).mul
        (measurable_subtype_coe.comp measurable_fst)))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun p ↦ by simp [v, borelDelta_unifTuple, mul_assoc]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : MGL n K → E}

theorem iwasawa_sum
    (he : ∀ (u : unip n K) g, f (u.val * g) = f g)
    (hl : IsLocallyConstant (fun k : maxK n K ↦ fun g ↦ f (g * k.val)))
    {S : maxK n K → E}
    (hs : ∀ k, HasSum (fun z ↦ (borelDelta (unifTuple K z))⁻¹ •
      f (diag (unifTuple K z) * k.val)) (S k)) :
    Integrable f ν ∧ ∫ g, f g ∂ν = c • ∫ k, S k ∂dk := by
  have hf : StronglyMeasurable f := by
    have h : IsLocallyConstant f := by
      rw [IsLocallyConstant.iff_exists_open]
      intro g
      obtain ⟨U, hU, h1, hu⟩ := (IsLocallyConstant.iff_exists_open _).mp hl 1
      have hop := (Homeomorph.mulLeft g).isOpenMap.comp
        (isOpen_maxK n K).isOpenEmbedding_subtypeVal.isOpenMap
      refine ⟨_, hop U hU, ⟨1, h1, mul_one g⟩, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact (congrFun (hu x hx) g).trans (congrArg f (mul_one g))
    exact h.continuous.stronglyMeasurable
  let w (z : Fin n → ℤ) := c * (borelDelta (unifTuple K z))⁻¹
  let F (p : maxK n K × (Fin n → ℤ)) := w p.2 • f (diag (unifTuple K p.2) * p.1.val)
  have h : IntegralEquiv ν f (dk.prod count) F := iwasawa_count H ha hq hf he
  have hS (k) : HasSum (fun z ↦ F (k, z)) (c • S k) := by
    simp_rw [F, w, mul_smul]
    exact (hs k).const_smul c
  have hi k : Integrable (fun z ↦ F (k, z)) count :=
    integrable_count_iff.mpr (hS k).summable.norm
  have htot : Integrable F (dk.prod count) := by
    refine (integrable_prod_iff h.right).mpr ⟨Filter.Eventually.of_forall hi, ?_⟩
    have hc : Continuous (fun k ↦ ∫ z, ‖F (k, z)‖ ∂count) :=
      (hl.comp (fun r ↦ ∫ z, ‖w z • r (diag (unifTuple K z))‖ ∂count)).continuous
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨h.integrable_iff.mpr htot, ?_⟩
  rw [h.integral_eq, integral_prod _ htot, ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
  dsimp only
  rw [integral_countable (hi k)]
  simpa [measureReal_def] using (hS k).tsum_eq

omit H ha hq

lemma exists_diag_measure :
    ∃ da : Measure (Fin n → Kˣ), IsHaarMeasure da ∧ da {a | ∀ i, ‖(a i : K)‖ = 1} = 1 := by
  let A : TopologicalSpace.PositiveCompacts (Fin n → Kˣ) :=
    ⟨⟨_, isClosedEmbedding_diag.isCompact_preimage (isCompact_maxK n K)⟩, by
      rw [((isOpen_maxK n K).preimage continuous_diag).interior_eq]
      exact ⟨1, Set.mem_preimage.mpr (by rw [map_one]; exact (maxK n K).one_mem)⟩⟩
  have e : {a | ∀ i, ‖(a i : K)‖ = 1} = (A : Set (Fin n → Kˣ)) :=
    Set.ext fun a ↦ (diag_mem_maxK a).symm
  exact ⟨haarMeasure A, inferInstance, by rw [e]; exact haarMeasure_self (K₀ := A)⟩

theorem qHaar_spherical (dx : Measure K) [IsAddHaarMeasure dx]
    (hx : dx (integers K) = 1)
    (he : ∀ (u : unip n K) g, f (u.val * g) = f g)
    (hr : ∀ g (k : maxK n K), f (g * k.val) = f g)
    {s : E} (hs : HasSum (fun z ↦ (borelDelta (unifTuple K z))⁻¹ •
      f (diag (unifTuple K z))) s) :
    let μ := qHaar (unip n K).subtype (unipHaar n dx) (localHaar n K)
    Integrable f μ ∧ ∫ g, f g ∂μ = s := by
  obtain ⟨m, hm, hm1⟩ := exists_diag_measure (K := K) (n := n)
  have hu : unipHaar n dx {u | u.val ∈ maxK n K} = 1 := by
    rw [unipHaar, Blocks.unipotentHaar_maxK, hx, one_pow]
  have h := borel_uak_local _ _ (haarProb _) hu hm1
  have hl : IsLocallyConstant (fun k : maxK n K ↦ fun g ↦ f (g * k.val)) := by
    simp_rw [hr]
    exact IsLocallyConstant.const _
  have e := iwasawa_sum h hm1 (isQHaar_qHaar h.emb _ _) he hl
    (S := fun _ ↦ s) (fun k ↦ by simpa only [hr] using hs)
  simpa using e

end OAI.NumberTheory.Langlands.MGL
