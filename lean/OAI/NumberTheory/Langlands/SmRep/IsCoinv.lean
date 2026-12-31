module

public import OAI.NumberTheory.Langlands.SmRep.CoinvariantsDefs

/-!
# Universal property for twisted coinvariants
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

/-- The universal linear quotient of `π` transforming as `χ` under `U`. -/
structure IsCoinv (π : SmRep G) (i : U →ₜ* G) (χ : U →ₜ* ℂˣ) (p : π →ₗ[ℂ] V) : Prop where
  surjective : Function.Surjective p
  apply_ρ (u : U) (x : π) : p (π.ρ (i u) x) = (χ u : ℂ) • p x
  factor {W : Type} [AddCommGroup W] [Module ℂ W] (q : π →ₗ[ℂ] W)
    (hq : ∀ u x, q (π.ρ (i u) x) = (χ u : ℂ) • q x) :
    ∃ r : V →ₗ[ℂ] W, ∀ x, r (p x) = q x

lemma coinv_isCoinv (π : SmRep G) (hn : Normalizes i χ f) :
    π.IsCoinv i χ (π.coinvProj i χ f).toLinearMap where
  surjective := π.coinvProj_surjective i χ f
  apply_ρ := π.coinvProj_ρ i χ f
  factor q hq := by
    refine ⟨(π.relationSub i χ f).toSubmodule.liftQ q ?_, fun _ => rfl⟩
    apply Submodule.span_le.mpr
    rintro _ ⟨h,u,x,rfl⟩
    obtain ⟨v,hv,he⟩ := hn h u
    rw [map_sub,map_smul, ← ρ_mul, hv, ρ_mul, he]
    change q _ = 0
    rw [map_sub,map_smul,hq,sub_self]

namespace IsCoinv

variable {p : π →ₗ[ℂ] V} (h : π.IsCoinv i χ p) {q : π →ₗ[ℂ] W}

def desc (h : π.IsCoinv i χ p) (q : π →ₗ[ℂ] W)
    (hq : ∀ u x, q (π.ρ (i u) x) = (χ u : ℂ) • q x) : V →ₗ[ℂ] W :=
  (h.factor q hq).choose

lemma desc_apply (hq) (x : π) : h.desc q hq (p x) = q x :=
  (h.factor q hq).choose_spec x

include h

lemma eq_zero {x : π} (hx : p x = 0) (q : π →ₗ[ℂ] W)
    (hq : ∀ u x, q (π.ρ (i u) x) = (χ u : ℂ) • q x) : q x = 0 := by
  rw [← h.desc_apply hq x, hx, map_zero]

lemma mem_span {x : π} (hx : p x = 0) :
    x ∈ Submodule.span ℂ {y | ∃ u z, y = π.ρ (i u) z - (χ u : ℂ) • z} := by
  rw [← Submodule.Quotient.mk_eq_zero]
  refine h.eq_zero hx (Submodule.mkQ _) ?_
  intro u z
  rw [← map_smul, ← sub_eq_zero, ← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨u,z,rfl⟩)

def equiv (hq : π.IsCoinv i χ q) : V ≃ₗ[ℂ] W where
  __ := h.desc q hq.apply_ρ
  invFun := hq.desc p h.apply_ρ
  left_inv := by
    rintro v
    obtain ⟨x,rfl⟩ := h.surjective v
    simp [desc_apply]
  right_inv := by
    rintro w
    obtain ⟨x,rfl⟩ := hq.surjective w
    simp [desc_apply]

lemma equiv_apply (hq : π.IsCoinv i χ q) (x : π) : h.equiv hq (p x) = q x :=
  h.desc_apply hq.apply_ρ x

lemma postcomp (r : V →ₗ[ℂ] W) (hr : Function.Bijective r) :
    π.IsCoinv i χ (r.comp p) where
  surjective := hr.2.comp h.surjective
  apply_ρ u x := by simp [h.apply_ρ]
  factor q hq := by
    let e := LinearEquiv.ofBijective r hr
    refine ⟨(h.desc q hq).comp e.symm.toLinearMap, fun x => ?_⟩
    change h.desc q hq (e.symm (e _)) = _
    rw [LinearEquiv.symm_apply_apply, desc_apply]

end IsCoinv

end OAI.NumberTheory.Langlands.SmRep
