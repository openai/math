module

public import OAI.NumberTheory.Langlands.PerfModuleBasic

/-!
# Regular coherent implies coherent
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open LinearMap Module

variable {R M N : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module R N]

lemma PerfModule.kernel_fp [FinitePresentation R M] (hn : PerfModule R N)
    (f : M →ₗ[R] N) (hf : Function.Surjective f) : FinitePresentation R (ker f) := by
  obtain ⟨_,p,hp⟩ := Module.Finite.exists_fin' R M
  let q := f.comp p
  let g : ker q →ₗ[R] ker f := p.restrict fun _ h => h
  obtain ⟨_,hn⟩ := hn
  have : FinitePresentation R (ker q) :=
    (PerfLength.syzygy ⟨(ker q).subtype_injective,
      q.exact_subtype_ker_map,hf.comp hp⟩ (.of_instances ..) hn.step).finitePresentation
  apply finitePresentation_of_surjective g
  · intro x
    obtain ⟨y,e⟩ := hp x.val
    have h : q y = 0 := (congrArg f e).trans x.prop
    exact ⟨⟨y,h⟩,Subtype.ext e⟩
  · have : (ker g).map (ker q).subtype = ker p := by
      ext x
      constructor
      · rintro ⟨y,h,rfl⟩
        exact congrArg Subtype.val (mem_ker.mp h)
      · intro h
        have h' : q x = 0 := (congrArg f (mem_ker.mp h)).trans (map_zero f)
        exact ⟨⟨x,h'⟩, mem_ker.mpr (Subtype.ext h),rfl⟩
    rw [← Submodule.fg_map_iff _ (ker q).subtype_injective,this]
    exact FinitePresentation.fg_ker p hp

lemma RegCoh.submodule_fp (h : RegCoh R) [FinitePresentation R M]
    (N : Submodule R M) (hn : N.FG) : FinitePresentation R N := by
  have : FinitePresentation R (M ⧸ N) :=
    finitePresentation_of_surjective N.mkQ N.mkQ_surjective (by simpa)
  rw [← N.ker_mkQ]
  exact (h _).kernel_fp N.mkQ N.mkQ_surjective

lemma RegCoh.range_fp (h : RegCoh R) [Module.Finite R M] [FinitePresentation R N]
    (f : M →ₗ[R] N) : FinitePresentation R (range f) := by
  apply h.submodule_fp
  rw [← Submodule.map_top]
  exact Module.Finite.fg_top.map _

lemma RegCoh.ker_fp (h : RegCoh R) [FinitePresentation R M] [FinitePresentation R N]
    (f : M →ₗ[R] N) : FinitePresentation R (ker f) := by
  rw [← ker_rangeRestrict]
  have := h.range_fp f
  exact (h _).kernel_fp f.rangeRestrict (range_eq_top.mp f.range_rangeRestrict)

end OAI.NumberTheory.Langlands
