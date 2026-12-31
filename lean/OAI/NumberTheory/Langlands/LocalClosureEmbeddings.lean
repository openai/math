module

public import OAI.NumberTheory.Langlands.PlacesCenter
public import OAI.NumberTheory.Langlands.ArchClosure

/-!
# Embeddings in an algebraic closure of a local field
-/

public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands

open Langlands

variable {F K : Type} [Field F] [NumberField F] [NontriviallyNormedField K] [LocalFld K]

open IntermediateField

lemma exists_finite_carrier (f : F →+* AlgClosure K) :
    ∃ E : IntermediateField K (AlgClosure K),
      FiniteDimensional K E ∧ ∀ x, f x ∈ E := by
  let b := Module.finBasis ℚ F
  let E := IntermediateField.adjoin K (Set.range (f ∘ b))
  refine ⟨E, finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x), fun x => ?_⟩
  rw [← b.sum_repr x, map_sum]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def, map_mul, eq_ratCast, map_ratCast, ← map_ratCast (algebraMap K (AlgClosure K))]
  exact E.mul_mem (E.algebraMap_mem _) (subset_adjoin _ _ ⟨i, rfl⟩)

lemma Place.exists_extend_bar (v : Place F) (f : F →+* AlgClosure K)
    (hf : ∀ x, ‖f x‖ = v.abv x) :
    ∃ g : v.Comp →+* AlgClosure K, Isometry g ∧ ∀ x, g (algebraMap F _ x) = f x := by
  obtain ⟨E, hE, h⟩ := exists_finite_carrier f
  let := FiniteDimensional.complete K E
  let f' := f.codRestrict E h
  exact ⟨E.val.toRingHom.comp (v.extend f' hf),
    isometry_subtype_coe.comp (v.isometry_extend f' hf),
    fun x => congrArg Subtype.val (v.extend_algebraMap f' hf x)⟩

lemma FinPlace.exists_extend_bar [IsUltrametricDist K] (f : F →+* AlgClosure K) :
    ∃ v : FinPlace F, v.p = resChar K ∧
      ∃ g : v.Comp →+* AlgClosure K, Isometry g ∧ ∀ x, g (algebraMap F _ x) = f x := by
  have hp : ‖((resChar K).val : AlgClosure K)‖ = ((resChar K).val : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap K (AlgClosure K)), norm_algebraMap'', norm_resChar]
  obtain ⟨v, he, hf⟩ := FinPlace.exists_of_hom f _ hp
  exact ⟨v, he, v.toPlace.exists_extend_bar f hf⟩

lemma exists_extend_bar (f : F →+* AlgClosure K) :
    ∃ (v : Place F) (g : v.Comp →+* AlgClosure K), Isometry g ∧
      ∀ x, g (algebraMap F _ x) = f x := by
  rcases LocalFld.dichotomy K with h | h
  · refine ⟨(InfinitePlace.mk ((archAlgEquiv K).toRingHom.comp f)).toPlace,
      Place.exists_extend_bar _ _ (fun x => ?_)⟩
    exact (norm_archAlgEquiv _ _).symm
  · obtain ⟨v, _, hv⟩ := FinPlace.exists_extend_bar f
    exact ⟨v.toPlace, hv⟩

lemma Place.eq_of_isometry {v w : Place F} {R : Type*} [NormedField R]
    {f : v.Comp →+* R} {g : w.Comp →+* R}
    (hf : Isometry f) (hg : Isometry g)
    (h : ∀ x, f (algebraMap F _ x) = g (algebraMap F _ x)) : v = w := by
  apply Place.ext
  intro x
  rw [← v.norm_algebraMap, ← w.norm_algebraMap,
    ← hf.norm_map_of_map_zero (map_zero _), ← hg.norm_map_of_map_zero (map_zero _), h]

end OAI.NumberTheory.Langlands
