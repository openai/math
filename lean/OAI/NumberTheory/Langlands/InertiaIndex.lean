module

public import OAI.NumberTheory.Langlands.ClosureHom.Open
public import OAI.NumberTheory.Langlands.RamificationIndices
public import OAI.NumberTheory.Langlands.LocalFieldDegree
public import Mathlib.GroupTheory.Index
import OAI.NumberTheory.Langlands.ClosureHom.Correspondence
import OAI.NumberTheory.Langlands.LocalFieldFundamentalIdentity
import OAI.NumberTheory.Langlands.RingHom.Continuous
import OAI.NumberTheory.Langlands.DegreeMap
import OAI.NumberTheory.Langlands.AbsGal.DegreeSurjective
import OAI.NumberTheory.Langlands.ZHat.ModIndex

/-!
# Inertia index under finite extensions

The absolute Galois image meets inertia with relative index the ramification
index. Equivalently for an unramified extension it contains inertia.
-/

public section

namespace OAI.NumberTheory.Langlands.Subgroup
open _root_.Subgroup

variable {G : Type*} [Group G]

/-- The variant of `relIndex_sup_left` where the *other* subgroup is normal. -/
lemma relIndex_sup_of_normal (H N : Subgroup G) [N.Normal] :
    H.relIndex (H ⊔ N) = H.relIndex N := by
  let j : N ≤ H ⊔ N := le_sup_right
  refine (Nat.card_congr (Equiv.ofBijective (quotientSubgroupOfEmbeddingOfLE H j)
    ⟨(quotientSubgroupOfEmbeddingOfLE H j).injective, ?_⟩)).symm
  intro x
  induction x using Quotient.inductionOn with
  | _ x =>
    obtain ⟨n,hn,h,hh,he⟩ := mem_sup_of_normal_left.mp
      (show x.val ∈ N ⊔ H from (sup_comm H N).le x.property)
    refine ⟨QuotientGroup.mk (⟨n,hn⟩ : N), ?_⟩
    rw [quotientSubgroupOfEmbeddingOfLE_apply_mk,QuotientGroup.eq]
    change n⁻¹ * x.val ∈ H
    rwa [← he, inv_mul_cancel_left]

/-- Factor index over a surjection. -/
lemma relIndex_ker_mul_index {G' : Type*} [Group G'] (H : Subgroup G)
    (f : G →* G') (hf : Function.Surjective f) :
    H.relIndex f.ker * (H.map f).index = H.index := by
  rw [← relIndex_sup_of_normal, index_map, f.range_eq_top.mpr hf,
    index_top, mul_one, relIndex_mul_index le_sup_left]

end OAI.NumberTheory.Langlands.Subgroup

namespace OAI.NumberTheory.Langlands.ClosureHom

open Analysis.Langlands Langlands

variable {K L : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
    (f : ClosureHom K L)

open Langlands.AbsGal

lemma degree_image (hf : Continuous f.base) :
    f.range.map (degree K).toMonoidHom = (powMonoidHom (resDegree K L)).range := by
  ext x
  constructor
  · rintro ⟨_,⟨σ,rfl⟩,rfl⟩
    exact ⟨_, (degree_galMap f hf σ).symm⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨σ,rfl⟩ := degree_surjective L x
    exact ⟨_,⟨σ,rfl⟩, degree_galMap f hf σ⟩


lemma relIndex_inertia (hf : Continuous f.base) :
    f.range.relIndex (inertia K) = ramIndex K L := by
  let := normedAlgebraOfIsometry f.base (f.base.isometry_of_continuous_local hf)
  have : NeZero (resDegree K L) := ⟨(resDegree_pos K L).ne'⟩
  have h := f.range.relIndex_ker_mul_index (degree K).toMonoidHom (degree_surjective K)
  rw [degree_image f hf, ZHat.index_pow,
    f.index_range (f.base.finite_of_continuous_local hf)] at h
  exact mul_right_cancel₀ (NeZero.ne _) (h.trans (ramIndex_mul_resDegree K L).symm)

/-- The extension is unramified iff the Galois image contains inertia. -/
lemma inertia_le_range (hf : Continuous f.base) :
    inertia K ≤ f.range ↔ ramIndex K L = 1 := by
  rw [← f.relIndex_inertia hf, Subgroup.relIndex_eq_one]

lemma map_inertia (hf : Continuous f.base) :
    (inertia L).map f.galMap.toMonoidHom = f.range ⊓ inertia K := by
  ext σ
  constructor
  · rintro ⟨σ,h,rfl⟩
    exact ⟨⟨_,rfl⟩,(f.galMap_mem_inertia hf _).mpr h⟩
  · rintro ⟨⟨σ,rfl⟩,h⟩
    exact ⟨_,(f.galMap_mem_inertia hf _).mp h,rfl⟩

lemma map_inertia_of_unram (hf : Continuous f.base) (he : ramIndex K L = 1) :
    (inertia L).map f.galMap.toMonoidHom = inertia K :=
  (f.map_inertia hf).trans (inf_eq_right.mpr ((f.inertia_le_range hf).mpr he))

end OAI.NumberTheory.Langlands.ClosureHom
