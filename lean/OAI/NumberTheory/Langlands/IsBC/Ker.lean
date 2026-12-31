module

public import OAI.NumberTheory.Langlands.Submodule
import OAI.Algebra.Langlands.DescSL

/-!
# Base change of kernels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Algebra.Langlands

variable {R S : Type} [CommRing R] [CommRing S] {σ : R →+* S}
variable {M M' : Type} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module S M']
variable {N N' : Type} [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module S N']


variable {f : M →ₛₗ[σ] M'} {g : N →ₛₗ[σ] N'}
variable {p : M →ₗ[R] N} {p' : M' →ₗ[S] N'}

lemma IsBC.surjective_of_square (hg : IsBC g)
    (comm : ∀ x, p' (f x) = g (p x)) (hp : Function.Surjective p) :
    Function.Surjective p' := by
  intro y
  change y ∈ p'.range
  induction y using hg.inductionOn with
  | mem y =>
    obtain ⟨x, rfl⟩ := hp y
    exact ⟨_, comm x⟩
  | add _ _ h h' => exact add_mem h h'
  | smul _ _ h => exact Submodule.smul_mem _ _ h

lemma IsBC.spanMap_ker (hf : IsBC f) (hg : IsBC g)
    (comm : ∀ x, p' (f x) = g (p x)) (hp : Function.Surjective p) :
    spanMap f p.ker = p'.ker := by
  apply le_antisymm
  · rw [spanMap_le]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    rw [Submodule.mem_comap, LinearMap.mem_ker, comm, hx, map_zero]
  · let q := (spanMap f p.ker).mkQ
    have h : p.ker ≤ (q.comp f).ker := by
      rw [LinearMap.ker_comp, Submodule.ker_mkQ]
      exact le_comap_spanMap
    let u := hg.lift (descLinear hp _ h)
    have : q = u.comp p' := hf.ext (by simp [comm, u])
    unfold q at this
    rw [← Submodule.ker_mkQ (spanMap f p.ker), this, LinearMap.ker_comp]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    simp [hx]

end OAI.NumberTheory.Langlands
