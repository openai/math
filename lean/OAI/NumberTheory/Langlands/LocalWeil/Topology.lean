module

public import OAI.NumberTheory.Langlands.LocalWeil.LocalBasic

import OAI.NumberTheory.Langlands.LocalFieldTime

/-!
# Topology on local Weil groups
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LocalWeil

open Topology

variable (K : Type) [NontriviallyNormedField K] [LocalFld K]

section Arch

variable [IsArch K]

private def sheet (b : Bool) := if b then j K else 1

private def cover (p : ℂˣ × Bool) := ofComplex K p.1 * sheet K p.2

private theorem open_cover : IsOpenQuotientMap (cover K) where
  continuous := ((ofComplex K).continuous.comp continuous_fst).mul
    ((continuous_of_discreteTopology (f := sheet K)).comp continuous_snd)
  surjective := by
    intro w
    induction w using arch_cases with
    | pos z => exact ⟨(z, false), mul_one _⟩
    | neg _ z => exact ⟨(z, true), rfl⟩
  isOpenMap := by
    rw [isOpenMap_iff_nhds_le]
    rintro ⟨z, b⟩
    let i (t : ℂˣ) := (t, b)
    have hi : Continuous i := continuous_id.prodMk continuous_const
    have : IsOpenMap (cover K ∘ i) :=
      (isOpenMap_mul_right (sheet K b)).comp (isOpenEmbedding_ofComplex K).isOpenMap
    refine (this.nhds_le z).trans ?_
    rw [← Filter.map_map]
    exact Filter.map_mono (hi.tendsto z)

private theorem proper_arch : IsProperMap (ntime K) := by
  refine isProperMap_of_comp_of_surj (open_cover K).continuous (ntime K).continuous ?_
    (open_cover K).surjective
  have hs (b) : ntime K (sheet K b) = 1 := by
    cases b <;> simp [sheet]
  have heq : ntime K ∘ cover K =
      (Homeomorph.inv _ ∘ localTime ℂ) ∘ Prod.fst := by
    funext p
    apply Multiplicative.toAdd.injective
    change (ntime K (ofComplex K p.1 * sheet K p.2)).toAdd = ((localTime ℂ p.1)⁻¹).toAdd
    rw [map_mul, hs, mul_one, ntime_ofComplex, toAdd_inv, localTime_norm,
      absDegree_complex, neg_neg, Nat.cast_ofNat]
  rw [heq]
  exact ((Homeomorph.inv _).isProperMap.comp (isProperMap_localTime ℂ)).comp
    isProperMap_fst_of_compactSpace

end Arch

section NA

variable [IsUltrametricDist K]

theorem isProperMap_degree : IsProperMap (degree K) :=
  isProperMap_snd_of_compactSpace.comp (isClosedEmbedding_toGalois_degree K).isProperMap

theorem isClosedEmbedding_toGalois_ntime :
    IsClosedEmbedding (fun w => (toGalois K w, ntime K w)) := by
  have hp : 0 < Real.log (resCard K) :=
    Real.log_pos (by exact_mod_cast one_lt_resCard K)
  let f (n : Multiplicative ℤ) : Multiplicative ℝ :=
    .ofAdd (n.toAdd * Real.log (resCard K))
  have hf : IsClosedEmbedding f :=
    (Homeomorph.mulRight₀ _ hp.ne').isClosedEmbedding.comp Int.isClosedEmbedding_coe_real
  have heq : (fun w => (toGalois K w, ntime K w)) =
      Prod.map id f ∘ (fun w => (toGalois K w, degree K w)) :=
    funext fun w => Prod.ext rfl (Multiplicative.toAdd.injective (ntime_apply_na w))
  rw [heq]
  exact (IsClosedEmbedding.id.prodMap hf).comp (isClosedEmbedding_toGalois_degree K)

end NA

instance [IsUltrametricDist K] : TotallyDisconnectedSpace (LocalWeil K) :=
  (totallyDisconnectedSpace_iff _).mpr
    (isTotallyDisconnected_of_image (toGalois K).continuous.continuousOn
      (injective_toGalois K) (isTotallyDisconnected_of_totallyDisconnectedSpace _))

theorem isProperMap_ntime : IsProperMap (ntime K) := by
  rcases LocalFld.dichotomy K with h | h
  · exact proper_arch K
  · exact isProperMap_snd_of_compactSpace.comp (isClosedEmbedding_toGalois_ntime K).isProperMap

instance [SecondCountableTopology (AbsGal K)] : SecondCountableTopology (LocalWeil K) := by
  rcases LocalFld.dichotomy K with h | h
  · have : SecondCountableTopology ℂˣ := Units.isEmbedding_val₀.secondCountableTopology
    exact (open_cover K).secondCountableTopology
  · exact (isClosedEmbedding_toGalois_degree K).isEmbedding.secondCountableTopology

end OAI.NumberTheory.Langlands.LocalWeil
