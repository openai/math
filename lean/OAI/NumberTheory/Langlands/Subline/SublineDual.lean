module

public import OAI.NumberTheory.Langlands.Subline
public import OAI.NumberTheory.Langlands.HasRankLinearMap
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Sublines and restriction to them -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.Subline

variable {R M N : Type} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (l : Subline R M)

def restrict := l.sub.subtype.dualMap

lemma surjective_restrict : Function.Surjective l.restrict := by
  obtain ⟨p,hp⟩ := l.split
  intro t
  exact ⟨t.comp p,LinearMap.ext fun x => congrArg t (hp x)⟩

lemma unique_restriction (hm : FiniteProjective R M) (l' : Subline R M)
    (h : LinearMap.ker l.restrict ≤ LinearMap.ker l'.restrict) :
    l' = l := by
  have := hm.finite
  have := hm.projective
  obtain ⟨p,hp⟩ := l.split
  apply l'.unique
  intro x hx
  have e : (p x).val = x := by
    apply (Module.bijective_dual_eval R M).1
    refine LinearMap.ext fun t => ?_
    let s : M →ₗ[R] R := (t.comp l.sub.subtype).comp p - t
    have hs : l.restrict s = 0 := LinearMap.ext fun v =>
      show t ((p (l.sub.subtype v)).val) - t v.val = 0 by rw [hp,sub_self]
    have hz : l'.restrict s = 0 := h hs
    exact sub_eq_zero.mp (DFunLike.congr_fun hz ⟨x,hx⟩)
  exact e ▸ (p x).2

lemma exists_restriction (hm : FiniteProjective R M) (hn : HasRank R N 1)
    (f : Module.Dual R M →ₗ[R] N) (hf : Function.Surjective f) :
    ∃ l : Subline R M, LinearMap.ker l.restrict = LinearMap.ker f := by
  have := hm.finite
  have := hm.projective
  have := hn.finite
  have := hn.projective
  obtain ⟨s,hs⟩ := Module.projective_lifting_property f LinearMap.id hf
  let e := LinearEquiv.ofBijective _ (Module.bijective_dual_eval R M)
  let g := e.symm.toLinearMap.comp f.dualMap
  have hg (u) (t : Module.Dual R M) : t (g u) = u (f t) :=
    DFunLike.congr_fun (e.apply_symm_apply (f.dualMap u)) t
  have split : LeftSplit g := by
    refine ⟨s.dualMap.comp e.toLinearMap,fun u => LinearMap.ext fun v => ?_⟩
    exact (hg u (s v)).trans (congrArg u (DFunLike.congr_fun hs v))
  refine ⟨range hn.dual split,Submodule.ext fun t => ?_⟩
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  constructor
  · intro h
    apply (Module.bijective_dual_eval R N).1
    rw [map_zero]
    exact LinearMap.ext fun u => (hg u t).symm.trans (DFunLike.congr_fun h ⟨_,u,rfl⟩)
  · intro h
    apply LinearMap.ext
    rintro ⟨_,u,rfl⟩
    exact (hg u t).trans (by rw [h,map_zero]; rfl)

end OAI.NumberTheory.Langlands.Subline
