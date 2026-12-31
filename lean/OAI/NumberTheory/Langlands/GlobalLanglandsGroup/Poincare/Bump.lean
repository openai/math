module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Poincare.Period
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.UrysohnsLemma
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral

/-!
# Equivariant bump functions

We need a function equivariant on the right under a compact subgroup and a central
character. Existence follows by averaging a bump against the inducing character.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Poincare

open MeasureTheory Set
open scoped Pointwise

variable {G H : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]

omit [T2Space G] in
lemma exists_equivariant_bump
    (j : H →* G) (hj : IsProperMap j)
    (χ : H →* ℂ) (hc : Continuous χ) (hχ : ∀ t, j t = 1 → χ t = 1) :
    ∃ f : G → ℂ, Continuous f ∧
      (∃ K : Set G, IsCompact K ∧ ∀ x, f x ≠ 0 → ∃ t, x * j t ∈ K) ∧
      f 1 ≠ 0 ∧ ∀ t x, f (x * j t) = χ t * f x := by
  -- Choose a small enough bump to keep the real part positive at 1.
  have hb : IsClosed {t | (χ (t⁻¹)).re ≤ 0} :=
    isClosed_le (Complex.continuous_re.comp (hc.comp continuous_inv)) continuous_const
  obtain ⟨b, hb1, hb0, hK, hb'⟩ :=
    exists_continuous_one_zero_of_isCompact (s := {(1 : G)}) isCompact_singleton
      (hj.isClosedMap _ hb) (disjoint_singleton_left.mpr (by
        rintro ⟨t, (ht : (χ (t⁻¹)).re ≤ 0), ht1⟩
        rw [hχ _ (by rw [map_inv, ht1, inv_one]), Complex.one_re] at ht
        exact not_le.mpr zero_lt_one ht))
  let K := tsupport b
  change IsCompact K at hK
  borelize H
  let μ : Measure H := Measure.haar
  let F (x : G) (t : H) := χ (t⁻¹) * ↑(b (x * j t))
  have hcF : Continuous (Function.uncurry F) :=
    (hc.comp continuous_snd.inv).mul
      (Complex.continuous_ofReal.comp
        (b.continuous.comp (continuous_fst.mul (hj.continuous.comp continuous_snd))))
  have hF (x t) (h : F x t ≠ 0) : x * j t ∈ K :=
    subset_tsupport _ (Complex.ofReal_ne_zero.mp (right_ne_zero_of_mul h))
  refine ⟨fun x ↦ ∫ t, F x t ∂μ, ?_, ⟨K, hK, ?_⟩, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨S, hS, hx⟩ := exists_compact_mem_nhds x
    refine (continuousOn_integral_of_compact_support
      (hj.isCompact_preimage (hS.inv.mul hK)) hcF.continuousOn ?_).continuousAt hx
    intro g t hg ht
    by_contra h
    apply ht
    change j t ∈ S⁻¹ * K
    rw [← inv_mul_cancel_left g (j t)]
    exact mul_mem_mul (inv_mem_inv.mpr hg) (hF _ _ h)
  · intro x hx
    by_contra! h
    exact hx (by
      have : ∀ t, F x t = 0 := fun t ↦ not_ne_iff.mp fun h' ↦ h t (hF _ _ h')
      simp only [this, integral_zero])
  · have hC : Continuous (F 1) := hcF.comp (continuous_const.prodMk continuous_id')
    have hI : Integrable (F 1) μ :=
      hC.integrable_of_hasCompactSupport (.of_support_subset_isCompact
        (hj.isCompact_preimage hK) fun t ht ↦ by simpa only [mem_preimage, one_mul] using hF _ _ ht)
    beta_reduce
    suffices 0 < (∫ t, F 1 t ∂μ).re from fun h ↦ this.ne (by rw [h, Complex.zero_re])
    change 0 < RCLike.re (∫ t, F 1 t ∂μ)
    rw [← integral_re hI]
    refine integral_pos_of_integrable_nonneg_nonzero (x := 1)
      (Complex.continuous_re.comp hC) hI.re ?_ ?_
    · intro t
      change 0 ≤ (F 1 t).re
      simp only [F, one_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
      rcases le_total 0 (χ (t⁻¹)).re with h|h
      · exact mul_nonneg h (hb' _).1
      · rw [hb0 (mem_image_of_mem _ h), Pi.zero_apply, mul_zero]
    · have : b 1 = 1 := hb1 (mem_singleton _)
      change (F 1 1).re ≠ 0
      simp [F, this]
  · intro s x
    beta_reduce
    rw [← integral_mul_left_eq_self _ (s⁻¹), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [F, map_mul, mul_inv_rev, inv_inv, map_inv,
      mul_assoc, mul_inv_cancel_left]
    rw [mul_left_comm]

/-- A bump at the identity with central character and compact invariance. -/
lemma exists_bump_mod
    (z : H →* G) (hz : IsProperMap z) (hz' : ∀ t x, z t * x = x * z t)
    (K : Subgroup G) (hK : IsCompact (K : Set G))
    (χ : H →* ℂ) (hc : Continuous χ) (hχ : ∀ t, z t ∈ K → χ t = 1) :
    ∃ f : G → ℂ, Continuous f ∧ CompactMod z f ∧ f 1 ≠ 0 ∧
      (∀ t x, f (x * z t) = χ t * f x) ∧
      (∀ k ∈ K, ∀ x, f (x * k) = f x) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let j : H × K →* G := {
    toFun := fun p ↦ z p.1 * p.2
    map_one' := by simp
    map_mul' := by
      rintro ⟨t, k⟩ ⟨u, l⟩
      change z (t * u) * ((k : G) * l) = (z t * k) * (z u * l)
      rw [map_mul, mul_assoc, ← mul_assoc (z u), hz' u]
      simp only [mul_assoc] }
  have hj : Continuous j :=
    (hz.continuous.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  have hjp : IsProperMap j := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨hj, fun S hS ↦ ?_⟩
    refine ((hz.isCompact_preimage (hS.mul hK)).prod isCompact_univ).of_isClosed_subset
      (hS.isClosed.preimage hj) ?_
    rintro ⟨t, k⟩ (h : z t * k ∈ S)
    refine ⟨?_, mem_univ _⟩
    change z t ∈ S * (K : Set G)
    rw [← mul_inv_cancel_right (z t) k]
    exact mul_mem_mul h (K.inv_mem k.property)
  obtain ⟨f, hf, ⟨S, hS, hs⟩, hf1, he⟩ :=
    exists_equivariant_bump j hjp (χ.comp (MonoidHom.fst _ _)) (hc.comp continuous_fst) (by
      rintro ⟨t, k⟩ (h : z t * k = 1)
      refine hχ t ?_
      rw [← mul_inv_cancel_right (z t) k, h, one_mul]
      exact K.inv_mem k.property)
  refine ⟨f, hf, ⟨_, hS.mul hK, ?_⟩, hf1, ?_, ?_⟩
  · intro x hx
    obtain ⟨⟨t, k⟩, (h : x * (z t * k) ∈ S)⟩ := hs x hx
    refine ⟨t, ?_⟩
    rw [← mul_assoc] at h
    rw [hz', ← mul_inv_cancel_right (x * z t) k]
    exact mul_mem_mul h (K.inv_mem k.property)
  · intro t x
    have h : f (x * (z t * 1)) = χ t * f x := he (t,1) x
    rwa [mul_one] at h
  · intro k hk x
    have h : f (x * (z 1 * k)) = χ 1 * f x := he (1,⟨k,hk⟩) x
    simpa only [map_one, one_mul] using h

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Poincare
