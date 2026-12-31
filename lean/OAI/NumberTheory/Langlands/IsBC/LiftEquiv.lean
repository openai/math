module

public import OAI.NumberTheory.Langlands.HasRankExact
import OAI.NumberTheory.Langlands.FiniteProjective.DualBasis
import Mathlib.RingTheory.Nakayama

/-! # Lifting equivalences through quotients -/

public section
namespace OAI.NumberTheory.Langlands

variable {R S : Type} [CommRing R] [CommRing S] {σ : R →+* S}
variable {M M' : Type} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module S M']
variable {N N' : Type} [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module S N']
variable {f : M →ₛₗ[σ] M'} {g : N →ₛₗ[σ] N'} {n : ℕ}

namespace IsBC

lemma surjective_of_ringHom (hf : IsBC f) (hs : Function.Surjective σ) :
    Function.Surjective f := by
  intro x
  induction x using hf.inductionOn with
  | mem x => exact ⟨x,rfl⟩
  | add _ _ hx hy =>
    obtain ⟨x,rfl⟩ := hx
    obtain ⟨y,rfl⟩ := hy
    exact ⟨_, map_add f x y⟩
  | smul a _ hx =>
    obtain ⟨x,rfl⟩ := hx
    obtain ⟨a,rfl⟩ := hs a
    exact ⟨_,map_smulₛₗ f a x⟩

lemma mem_ker_smul (hf : IsBC f) (hm : FiniteProjective R M)
    {x} (hx : f x = 0) : x ∈ RingHom.ker σ • (⊤ : Submodule R M) := by
  obtain ⟨k,v,d,h⟩ := hm.exists_dual_basis
  rw [← h x]
  apply Submodule.sum_mem
  intro i _
  obtain ⟨d',hd',-⟩ := hf (σ.toSemilinearMap.comp (d i))
  have r : d i x ∈ RingHom.ker σ :=
    RingHom.mem_ker.mpr ((hd' x).symm.trans (by rw [hx, map_zero]))
  exact Submodule.smul_mem_smul r trivial

lemma surjective_of_quotient (hf : IsBC f) (hg : IsBC g) (hn : FiniteProjective R N)
    (hs : Function.Surjective σ) (hr : ∀ a, IsUnit (σ a) → IsUnit a)
    (r : M →ₗ[R] N) (r' : M' →ₗ[S] N') (e : ∀ x, g (r x) = r' (f x))
    (h : Function.Surjective r') : Function.Surjective r := by
  have hj : RingHom.ker σ ≤ (⊥ : Ideal R).jacobson := by
    intro a ha
    rw [RingHom.mem_ker] at ha
    rw [Ideal.mem_jacobson_bot]
    intro y
    apply hr
    simp [ha]
  rw [← LinearMap.range_eq_top, eq_top_iff]
  apply Submodule.le_of_le_smul_of_le_jacobson_bot hn.finite.fg_top hj
  intro y _
  obtain ⟨x,hx⟩ := (h.comp (hf.surjective_of_ringHom hs)) (g y)
  refine Submodule.mem_sup.mpr ⟨_,⟨x,rfl⟩,_,hg.mem_ker_smul hn ?_,add_sub_cancel _ _⟩
  rw [map_sub, e, sub_eq_zero]
  exact hx.symm

lemma exists_equiv_of_quotient (hf : IsBC f) (hg : IsBC g)
    (hm : HasRank R M n) (hn : HasRank R N n)
    (hs : Function.Surjective σ) (hr : ∀ a, IsUnit (σ a) → IsUnit a)
    (e : M' ≃ₗ[S] N') :
    ∃ d : M ≃ₗ[R] N, ∀ x, g (d x) = e (f x) := by
  let := Module.compHom N' σ
  have := hm.projective
  let gR : N →ₗ[R] N' := ⟨g.toAddMonoidHom, fun _ _ ↦ map_smulₛₗ g _ _⟩
  let t := e.toLinearMap.comp f
  let tR : M →ₗ[R] N' := ⟨t.toAddMonoidHom, fun _ _ ↦ map_smulₛₗ t _ _⟩
  obtain ⟨r,h⟩ := Module.projective_lifting_property gR tR (hg.surjective_of_ringHom hs)
  have he (x) : g (r x) = e (f x) := DFunLike.congr_fun h x
  have surj := hf.surjective_of_quotient hg hn.toFiniteProjective hs hr r e.toLinearMap
    he e.surjective
  exact ⟨LinearEquiv.ofBijective r ⟨hm.injective_of_surjective hn surj,surj⟩,he⟩

end IsBC
end OAI.NumberTheory.Langlands
