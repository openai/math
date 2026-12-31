module

public import OAI.NumberTheory.Langlands.NumberField.InfinitePlace.Arch
public import OAI.NumberTheory.Langlands.LocalFieldArch

/-!
# Preferred coordinates by archEmb
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.NumberField.InfinitePlace
open _root_.NumberField _root_.NumberField.InfinitePlace

open Langlands Classical

variable {F : Type} [Field F] [NumberField F] (v : InfinitePlace F)

/-- Embedding in local Weil coordinates. -/
def oriented : F →+* ℂ := (archEmb _).comp (algebraMap F v.Comp)

lemma mk_oriented : InfinitePlace.mk (oriented v) = v := by
  ext x
  exact ((isometry_archEmb _).norm_map_of_map_zero (map_zero _) _).trans
    (v.toPlace.norm_algebraMap x)

lemma oriented_pair (τ : F →+* ℂ) :
    InfinitePlace.mk τ = v ↔ τ = oriented v ∨ τ = ComplexEmbedding.conjugate (oriented v) := by
  rw [eq_comm]
  exact ((congrArg (· = InfinitePlace.mk τ) (mk_oriented v)).symm.to_iff.trans
    InfinitePlace.mk_eq_iff).trans (or_congr eq_comm eq_comm)

lemma oriented_conj :
    ComplexEmbedding.conjugate (oriented v) = oriented v ↔ v.IsReal := by
  rw [← ComplexEmbedding.isReal_iff, ← InfinitePlace.isReal_mk_iff, mk_oriented]


@[to_additive]
lemma prod_oriented {M : Type*} [CommMonoid M] (f : (F →+* ℂ) → M) :
    ∏ τ, f τ = ∏ v : InfinitePlace F, (f (oriented v) *
      if v.IsReal then 1 else f (ComplexEmbedding.conjugate (oriented v))) := by
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk]
  refine Finset.prod_congr rfl fun v _ => ?_
  have e : ({τ | InfinitePlace.mk τ = v} : Finset _) =
      ({oriented v, ComplexEmbedding.conjugate (oriented v)} : Finset _) := by
    ext τ
    simp [oriented_pair]
  rw [e]
  by_cases h : v.IsReal
  · rw [(oriented_conj v).mpr h, Finset.insert_eq_of_mem (Finset.mem_singleton_self _),
      Finset.prod_singleton, ite_eq_left h, mul_one]
  rw [Finset.prod_insert (by simpa using Ne.symm ((oriented_conj v).not.mpr h)),
    Finset.prod_singleton, ite_eq_right h]

end OAI.NumberTheory.Langlands.NumberField.InfinitePlace
