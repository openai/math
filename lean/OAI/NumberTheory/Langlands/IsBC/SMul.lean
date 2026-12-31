module

public import OAI.NumberTheory.Langlands.IsBC.AlgebraBasic

/-!
# Base change and invertibility of an element
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {R S : Type} [CommRing R] [CommRing S] {σ : R →+* S}
variable {M M' : Type} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module S M']


lemma IsBC.bijective_smul {f : M →ₛₗ[σ] M'} (hf : IsBC f) {r : R}
    (hr : Function.Bijective (fun x : M ↦ r • x)) :
    Function.Bijective (fun x : M' ↦ σ r • x) := by
  let e := LinearEquiv.ofBijective (r • LinearMap.id : M →ₗ[R] M) hr
  let g := hf.lift (f.comp e.symm.toLinearMap)
  have h : σ r • g = LinearMap.id := by
    refine hf.ext fun x ↦ ?_
    simp only [g, LinearMap.smul_apply, hf.lift_apply, LinearMap.comp_apply,
      ← f.map_smulₛₗ]
    exact congrArg f (e.apply_symm_apply x)
  have hg (x) : σ r • g x = x := DFunLike.congr_fun h x
  exact ⟨Function.LeftInverse.injective (g := g) (fun x ↦ (g.map_smul _ _).trans (hg x)),
    fun x ↦ ⟨_, hg x⟩⟩

end OAI.NumberTheory.Langlands
