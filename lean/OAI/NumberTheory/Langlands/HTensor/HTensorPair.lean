module

public import OAI.NumberTheory.Langlands.HTensor.HTensorIsometry
import OAI.Analysis.Langlands.AntilinearIsometricInvolutions

/-!
# Pairing of Hilbert tensor products

`HTensor.mapStar`: functoriality on conjugate-linear maps (via an auxiliary conjugation).
`HTensor.pair`: tensor product of bilinear forms, via conjugate-linear Riesz maps.
-/

noncomputable section
public section

namespace OAI.NumberTheory.Langlands.HTensor

open Analysis.Langlands

open scoped ComplexConjugate

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace G] [CompleteSpace H]

section

variable (f : E →L⋆[𝕜] G) (g : F →L⋆[𝕜] H)

private lemma exists_mapStar :
    ∃ T : E ⊗₂[𝕜] F →L⋆[𝕜] G ⊗₂[𝕜] H, ‖T‖ ≤ ‖f‖ * ‖g‖ ∧
    ∀ x y, T (x ⊗₂ₜ[𝕜] y) = f x ⊗₂ₜ[𝕜] g y := by
  obtain ⟨s, hs⟩ := exists_conjugation 𝕜 G
  obtain ⟨t, ht⟩ := exists_conjugation 𝕜 H
  let u := liftIsoStar (𝕜 := 𝕜) (fun x y => s x ⊗₂ₜ[𝕜] t y) (by simp [anti_inner_map_map])
  refine ⟨u.toContinuousLinearMap.comp (map (s.toContinuousLinearMap.comp f)
    (t.toContinuousLinearMap.comp g)), ?_, ?_⟩
  · grw [ContinuousLinearMap.opNorm_comp_le, norm_map_le,
      ContinuousLinearMap.opNorm_comp_le, ContinuousLinearMap.opNorm_comp_le,
      u.norm_toContinuousLinearMap_le, s.norm_toContinuousLinearMap_le,
      t.norm_toContinuousLinearMap_le, one_mul, one_mul, one_mul]
  · simp [u, hs _, ht _]

/-- Map induced by two conjugate-linear maps. -/
def mapStar : E ⊗₂[𝕜] F →L⋆[𝕜] G ⊗₂[𝕜] H := (exists_mapStar f g).choose

lemma norm_mapStar_le : ‖mapStar f g‖ ≤ ‖f‖ * ‖g‖ := (exists_mapStar f g).choose_spec.1

@[simp] lemma mapStar_tmul (x : E) (y : F) :
    mapStar f g (x ⊗₂ₜ[𝕜] y) = f x ⊗₂ₜ[𝕜] g y :=
  (exists_mapStar f g).choose_spec.2 x y

end

open InnerProductSpace

private def rep (f : E →L[𝕜] G →L[𝕜] 𝕜) : E →L⋆[𝕜] G :=
  (toDual 𝕜 G).symm.toLinearIsometry.toContinuousLinearMap.comp f

private lemma rep_inner (f : E →L[𝕜] G →L[𝕜] 𝕜) (x : E) (z : G) :
    inner 𝕜 (rep f x) z = f x z := toDual_symm_apply

private lemma norm_rep_le (f : E →L[𝕜] G →L[𝕜] 𝕜) : ‖rep f‖ ≤ ‖f‖ :=
  (rep f).opNorm_le_bound (norm_nonneg f) fun x => by
    change ‖(toDual 𝕜 G).symm (f x)‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    exact f.le_opNorm _

variable (f : E →L[𝕜] G →L[𝕜] 𝕜) (g : F →L[𝕜] H →L[𝕜] 𝕜)

/-- Tensor product of bilinear forms. -/
def pair : E ⊗₂[𝕜] F →L[𝕜] G ⊗₂[𝕜] H →L[𝕜] 𝕜 :=
  (innerSL 𝕜).comp (mapStar (rep f) (rep g))

@[simp] lemma pair_tmul_tmul (x : E) (y : F) (z : G) (w : H) :
    pair f g (x ⊗₂ₜ[𝕜] y) (z ⊗₂ₜ[𝕜] w) = f x z * g y w := by
  simp [pair, rep_inner]

lemma norm_pair_le : ‖pair f g‖ ≤ ‖f‖ * ‖g‖ := by
  apply (pair f g).opNorm_le_bound (mul_nonneg (norm_nonneg f) (norm_nonneg g))
  intro t
  grw [pair, ContinuousLinearMap.comp_apply, innerSL_apply_norm,
    ContinuousLinearMap.le_opNorm, norm_mapStar_le, norm_rep_le, norm_rep_le]

end OAI.NumberTheory.Langlands.HTensor
