module

public import OAI.NumberTheory.Langlands.SmRep.IsCoinv
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Coinvariants of external tensor products
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

variable {U : Type} [Group U] [TopologicalSpace U]
variable {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module ℂ V] [Module ℂ W]
variable {π σ τ : SmRep G} {i : U →ₜ* G} {χ : U →ₜ* ℂˣ} {f : H →ₜ* G}
variable {N : Type} [Group N] [TopologicalSpace N]

open scoped TensorProduct

lemma IsCoinv.outer {ν : SmRep H} {j : N →ₜ* H} {χ' : N →ₜ* ℂˣ}
    {p : π →ₗ[ℂ] V} {q : ν →ₗ[ℂ] W}
    (hp : π.IsCoinv i χ p) (hq : ν.IsCoinv j χ' q) :
    (π.outer ν).IsCoinv (i.prodMap j) (χ.coprod χ') (TensorProduct.map p q) where
  surjective := TensorProduct.map_surjective hp.surjective hq.surjective
  apply_ρ := by
    rintro ⟨u,n⟩ z
    induction z using TensorProduct.inductionOn with
    | add _ _ h k => rw [map_add,map_add,map_add,h,k,smul_add]
    | tmul x y =>
      change TensorProduct.map p q ((π.outer ν).ρ (i u,j n) _) = _
      rw [outer_ρ_tmul,TensorProduct.map_tmul,TensorProduct.map_tmul,
        hp.apply_ρ,hq.apply_ρ, ← TensorProduct.smul_tmul',TensorProduct.tmul_smul,smul_smul]
      rfl
  factor {Z} _ _ r hr := by
    have hh (u : U) (n : N) (x : π) (y : ν) :
        r (π.ρ (i u) x ⊗ₜ[ℂ] ν.ρ (j n) y) =
          ((χ u : ℂ) * (χ' n : ℂ)) • r (x ⊗ₜ[ℂ] y) := by
      rw [← outer_ρ_tmul π ν (i u,j n)]
      exact hr (u,n) _
    let B : π →ₗ[ℂ] ν →ₗ[ℂ] Z := TensorProduct.curry r
    obtain ⟨a,ha⟩ := hp.factor B (by
      intro u x
      ext y
      change r _ = (χ u : ℂ) • r (x ⊗ₜ[ℂ] y)
      simpa using hh u 1 x y)
    obtain ⟨b,hb⟩ := hq.factor a.flip (by
      intro n y
      ext v
      obtain ⟨x,rfl⟩ := hp.surjective v
      rw [LinearMap.smul_apply, LinearMap.flip_apply, LinearMap.flip_apply, ha]
      change r _ = _ • r _
      simpa using hh 1 n x y)
    refine ⟨TensorProduct.lift b.flip, ?_⟩
    intro z
    induction z using TensorProduct.inductionOn with
    | add _ _ h k => rw [map_add,map_add,map_add,h,k]
    | tmul x y =>
      rw [TensorProduct.map_tmul,TensorProduct.lift.tmul,LinearMap.flip_apply,hb,
        LinearMap.flip_apply,ha]
      rfl

end OAI.NumberTheory.Langlands.SmRep
