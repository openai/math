module

public import OAI.NumberTheory.Langlands.NormOneIdeleClassCompactness
import OAI.NumberTheory.Langlands.RestrictedProduct.Tprod

/-!
# Compactness of bounded ideles with modulus bounded away from zero
-/

public section

noncomputable section

open Filter Topology NumberField
open scoped NNReal RestrictedProduct

namespace OAI.NumberTheory.Langlands

variable {K : Type} [Field K] [NumberField K]

open Set

lemma compact_lift_open {X Y : Type*} [TopologicalSpace X] [WeaklyLocallyCompactSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsOpenMap f) {s : Set Y}
    (hs : IsCompact s) (h : s ⊆ range f) :
    ∃ t : Set X, IsCompact t ∧ s ⊆ f '' t := by
  refine hs.induction_on ?_ ?_ ?_ ?_
  · exact ⟨_, isCompact_empty, empty_subset _⟩
  · rintro _ _ e ⟨_, hc, hs⟩
    exact ⟨_, hc, e.trans hs⟩
  · rintro _ _ ⟨_, hc, hs⟩ ⟨_, hc', hs'⟩
    exact ⟨_, hc.union hc', by rw [image_union]; exact union_subset_union hs hs'⟩
  · intro y hy
    obtain ⟨x, rfl⟩ := h hy
    obtain ⟨t, hc, ht⟩ := exists_compact_mem_nhds x
    exact ⟨_, mem_nhdsWithin_of_mem_nhds (hf.image_mem_nhds ht), t, hc, Subset.rfl⟩

theorem Adele.finite_preimage_algebraMap {s : Set (Adele K)} (hs : IsCompact s) :
    (algebraMap K (Adele K) ⁻¹' s).Finite := by
  let : TopologicalSpace K := ⊥
  have : DiscreteTopology K := ⟨rfl⟩
  exact isCompact_iff_finite.mp ((isClosedEmbedding_diag K).isCompact_preimage hs)

namespace Idele

open Analysis.Langlands
open scoped Pointwise

theorem isCompact_val_class {s : Set (Adele K)} (hs : IsCompact s)
    {t : Set (IdeleClass K)} (ht : IsCompact t) :
    IsCompact {x : Idele K | x.val ∈ s ∧ IdeleClass.mk K x ∈ t} := by
  obtain ⟨Y, hc, h⟩ := compact_lift_open (IdeleClass.isOpenQuotientMap_mk K).isOpenMap ht
    (fun _ _ => IdeleClass.mk_surjective K _)
  let s' := s * ((fun y => (y⁻¹).val) '' Y)
  have hf : (Units.val ⁻¹' (algebraMap K _ ⁻¹' s')).Finite :=
    (Adele.finite_preimage_algebraMap
      (hs.mul (hc.image (Units.continuous_val.comp continuous_inv)))).preimage
      Units.val_injective.injOn
  refine ((hf.image (principal K)).isCompact.mul hc).of_isClosed_subset
    ((hs.isClosed.preimage Units.continuous_val).inter
      (ht.isClosed.preimage (IdeleClass.mk K).continuous)) ?_
  rintro x ⟨hx, hx'⟩
  obtain ⟨y, hy, hxy⟩ := h hx'
  obtain ⟨a, ha⟩ := (IdeleClass.mk_eq_one (x / y)).mp (by rw [map_div, hxy, div_self'])
  refine ⟨_, ⟨a, ?_, ha⟩, y, hy, div_mul_cancel ..⟩
  change (principal K a).val ∈ s'
  rw [ha, div_eq_mul_inv, Units.val_mul]
  exact mul_mem_mul hx ⟨_, hy, rfl⟩

theorem modulus_bound {s : Set (Adele K)} (hs : IsCompact s) :
    ∃ b : ℝ≥0ˣ, ∀ x : Idele K, x.val ∈ s → modulus K x ≤ b := by
  let f (v : Place K) (x : v.Comp) := max 1 (Langlands.modulus _ x)
  have hf : ∀ᶠ v in cofinite, ∀ x ∈ v.ring, f v x = 1 := by
    refine Place.eventually_iff_finite.mpr (Eventually.of_forall fun v x hx => max_eq_left ?_)
    rw [← NNReal.coe_le_coe, NNReal.coe_one, coe_modulus]
    exact pow_le_one₀ (norm_nonneg _) hx
  obtain ⟨b, hb⟩ := hs.bddAbove_image (RestrictedProduct.continuous_tprod Place.isOpen_ring
    (fun _ => continuous_const.max (continuous_modulus _)) hf).continuousOn
  refine ⟨Units.mk0 (max b 1) (by positivity), fun x hx =>
    Units.val_le_val.mp (le_trans ?_ (hb ⟨_, hx, rfl⟩ |>.trans (le_max_left ..)))⟩
  exact le_of_tendsto_of_tendsto'
    ((hasProd_modulus x).map (Units.coeHom _) Units.continuous_val)
    (RestrictedProduct.multipliable hf x.val).hasProd
    (fun _ => Finset.prod_le_prod (fun _ _ => le_max_right ..))

theorem isCompact_val_modulus {s : Set (Adele K)} (hs : IsCompact s) (a : ℝ≥0ˣ) :
    IsCompact {x : Idele K | x.val ∈ s ∧ a ≤ modulus K x} := by
  obtain ⟨b, hb⟩ := modulus_bound hs
  have hle (u v) : logEquiv u ≤ logEquiv v ↔ u ≤ v :=
    Real.log_le_log_iff u.coe_nnreal_pos v.coe_nnreal_pos
  have h : IsCompact (Icc a b) := by
    have hc : IsCompact (Icc (logEquiv a) (logEquiv b)) :=
      show IsCompact (Icc (logEquiv a).toAdd (logEquiv b).toAdd) from isCompact_Icc
    have hc' : IsCompact (logEquiv ⁻¹' (Icc (logEquiv a) (logEquiv b))) :=
      logEquiv.toHomeomorph.isProperMap.isCompact_preimage hc
    convert hc' using 1
    ext; simp only [mem_preimage, mem_Icc, hle]
  convert isCompact_val_class hs
    ((IdeleClass.isProperMap_modulus K).isCompact_preimage h) using 1
  symm
  ext x
  simp only [mem_ofPred, mem_preimage, IdeleClass.modulus_mk, mem_Icc]
  exact and_congr_right fun hx => and_iff_left (hb x hx)

end Idele

end OAI.NumberTheory.Langlands
