module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import OAI.NumberTheory.Langlands.HilbRepDefs

/-!
# Core operations on Hilbert representations

Twist by a continuous character. Complex conjugation (realized on `StrongDual ℂ π`
via the conjugate-linear Riesz isomorphism, as is convenient when comparing to the
contragredient). Both representations have evident irreducibility and diagonal
coefficient formulas, so we can use them on `HilbDual` with no further imports.

`open scoped OAI.NumberTheory.Langlands.HilbRep` to activate a Hilbert space instance on
`StrongDual`s.
-/

@[expose] public section

noncomputable section

open InnerProductSpace

namespace OAI.NumberTheory.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G]

namespace HilbRep

/-- Twist by a continuous character. -/
abbrev twist (π : HilbRep G) (χ : G →ₜ* ℂˣ) : HilbRep G where
  V := π.V
  ρ := {
    toFun g := (χ g : ℂ) • π.ρ g
    map_one' := by simp
    map_mul' := by
      intro x y
      rw [map_mul, map_mul, Units.val_mul, mul_smul, smul_mul_assoc, mul_smul_comm]
  }
  continuous_ρ x := (Units.continuous_val.comp χ.continuous).smul (π.continuous_ρ x)

lemma twist_ρ (π : HilbRep G) (χ : G →ₜ* ℂˣ) (g : G) (x : π) :
    (π.twist χ).ρ g x = (χ g : ℂ) • π.ρ g x :=
  rfl

lemma Unitary.twist {π : HilbRep G} (h : π.Unitary) (χ : G →ₜ* ℂˣ)
    (hu : ∀ g, ‖(χ g : ℂ)‖ = 1) : (π.twist χ).Unitary := by
  intro g x
  rw [twist_ρ, norm_smul, hu, h, one_mul]

lemma Irred.twist {π : HilbRep G} (h : π.Irred) (χ : G →ₜ* ℂˣ) : (π.twist χ).Irred := by
  refine ⟨h.1, ?_⟩
  intro S hS hs
  apply h.2 S hS
  intro g x hx
  have hx' := S.smul_mem ((χ g : ℂ)⁻¹) (hs g hx)
  rwa [twist_ρ, inv_smul_smul₀ (χ g).ne_zero] at hx'

section Riesz

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E]

/-- Dual inner product via the Riesz isomorphism. -/
scoped instance : InnerProductSpace 𝕜 (StrongDual 𝕜 E) where
  inner x y := ⟪(toDual 𝕜 E).symm y, (toDual 𝕜 E).symm x⟫_𝕜
  norm_sq_eq_re_inner x := by rw [← norm_sq_eq_re_inner, LinearIsometryEquiv.norm_map]
  conj_inner_symm _ _ := inner_conj_symm _ _
  add_left x y z := by rw [map_add, inner_add_right]
  smul_left x y r := by rw [map_smulₛₗ, inner_smul_right]

lemma inner_toDual_toDual (x y : E) :
    ⟪toDual 𝕜 E x, toDual 𝕜 E y⟫_𝕜 = ⟪y, x⟫_𝕜 := by
  let e := toDual 𝕜 E
  change ⟪e.symm (e y), e.symm (e x)⟫_𝕜 = _
  rw [e.symm_apply_apply, e.symm_apply_apply]

end Riesz

/-- Complex conjugate representation. -/
abbrev conj (π : HilbRep G) : HilbRep G :=
  let e := toDual ℂ π
  { V := StrongDual ℂ π
    ρ := {
      toFun g :=
        e.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((π.ρ g).comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap)
      map_one' := by
        apply ContinuousLinearMap.ext
        intro x
        change e (π.ρ 1 (e.symm x)) = x
        rw [map_one, one_apply_eq_self, e.apply_symm_apply]
      map_mul' := by
        intro g h
        apply ContinuousLinearMap.ext
        intro x
        change e (π.ρ (g * h) (e.symm x)) =
          e (π.ρ g (e.symm (e (π.ρ h (e.symm x)))))
        rw [map_mul, e.symm_apply_apply]
        rfl
    }
    continuous_ρ x := e.continuous.comp (π.continuous_ρ (e.symm x)) }

lemma conj_ρ (π : HilbRep G) (g : G) (x : π) :
    π.conj.ρ g (toDual ℂ π x) = toDual ℂ π (π.ρ g x) := by
  let e := toDual ℂ π
  change e (π.ρ g (e.symm (e x))) = _
  rw [e.symm_apply_apply]

lemma Unitary.conj {π : HilbRep G} (h : π.Unitary) : π.conj.Unitary := by
  intro g y
  obtain ⟨x, rfl⟩ := (toDual ℂ π).surjective y
  rw [conj_ρ, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, h g x]

lemma Irred.conj {π : HilbRep G} (h : π.Irred) : π.conj.Irred := by
  have := h.1
  let e := toDual ℂ π
  refine ⟨e.injective.nontrivial, fun S hS hs => ?_⟩
  let T := S.comap e.toLinearEquiv.toLinearMap
  have ht : π.Stable T := by
    intro g x hx
    change toDual ℂ π (π.ρ g x) ∈ S
    rw [← conj_ρ]
    exact hs g hx
  rcases h.2 T (hS.preimage e.continuous) ht with hT | hT
  · left
    refine le_bot_iff.mp ?_
    intro y hy
    obtain ⟨x, rfl⟩ := e.surjective y
    have hx : x = 0 := by
      have : x ∈ T := hy
      rwa [hT, Submodule.mem_bot] at this
    rw [hx, map_zero]
    exact Submodule.zero_mem _
  · right
    refine Submodule.eq_top_iff'.mpr fun y => ?_
    obtain ⟨x, rfl⟩ := e.surjective y
    exact (show x ∈ T by rw [hT]; exact Submodule.mem_top)

lemma diagonal_twist (π : HilbRep G) (χ : G →ₜ* ℂˣ) :
    (π.twist χ).diagonal =
      (fun f g => (χ g : ℂ) * f g) '' π.diagonal := by
  rw [diagonal, diagonal, ← Set.range_comp]
  exact congrArg Set.range (funext fun x => funext fun g => inner_smul_right ..)

lemma diagonal_conj (π : HilbRep G) :
    π.conj.diagonal =
      (fun f g => starRingEnd ℂ (f g)) '' π.diagonal := by
  rw [diagonal, diagonal, ← Set.range_comp]
  rw [← (toDual ℂ π).surjective.range_comp]
  refine congrArg Set.range (funext fun x => funext fun g => ?_)
  change ⟪toDual ℂ π x, π.conj.ρ g (toDual ℂ π x)⟫_ℂ =
    starRingEnd ℂ ⟪x, π.ρ g x⟫_ℂ
  rw [conj_ρ, inner_toDual_toDual, inner_conj_symm]

end HilbRep

namespace HilbDual

variable (τ : HilbDual G)

/-- Twist of a class by a unitary character. -/
def twist (χ : G →ₜ* ℂˣ) (hu : ∀ g, ‖(χ g : ℂ)‖ = 1) : HilbDual G :=
  (τ.rep.twist χ).mkDual (τ.unitary.twist χ hu) (τ.irred.twist χ)

lemma diagonal_twist (χ : G →ₜ* ℂˣ) (hu : ∀ g, ‖(χ g : ℂ)‖ = 1) :
    (τ.twist χ hu).diagonal =
      (fun f g => (χ g : ℂ) * f g) '' τ.diagonal := by
  rw [← τ.diagonal_rep]
  exact τ.rep.diagonal_twist χ

/-- Dual class (via conjugation as the representations are unitary). -/
def dual : HilbDual G :=
  τ.rep.conj.mkDual τ.unitary.conj τ.irred.conj

lemma diagonal_dual :
    τ.dual.diagonal =
      (fun f g => starRingEnd ℂ (f g)) '' τ.diagonal := by
  rw [← τ.diagonal_rep]
  exact τ.rep.diagonal_conj

end HilbDual

end OAI.NumberTheory.Langlands
