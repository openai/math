module

public import OAI.NumberTheory.Langlands.HilbRep.Sm
import OAI.NumberTheory.Langlands.HilbRep.SmBasic
import OAI.NumberTheory.Langlands.HilbRep.Completion
import OAI.NumberTheory.Langlands.SmRep.Fixed
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Separation.Extreme

/-! A countable-dimensional unitarizable smooth representation has enough maps
to unitary irreducibles. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Separation

open Set Submodule
open scoped InnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G]
  {π : SmRep G} {H : HilbRep G} (hu : H.Unitary)
  (j : π →ₗ[ℂ] H) (comm : ∀ g x, H.ρ g (j x) = j (π.ρ g x))

include hu comm

private lemma positive {S : Submodule ℂ H} [S.HasOrthogonalProjection] (hs : H.Stable S) :
    Positive π (fun x y => ⟪S.starProjection (j x), j y⟫_ℂ) where
  add := by intros; rw [map_add,map_add,inner_add_left]
  smul := by intros; rw [map_smul,map_smul,inner_smul_left]
  flip x y := (inner_conj_symm ..).trans (S.inner_starProjection_left_eq_right ..).symm
  nonneg _ := S.re_inner_starProjection_nonneg _
  invariant g x y := by
    have e : S.starProjection (j (π.ρ g x)) = H.ρ g (S.starProjection (j x)) := by
      apply eq_starProjection_of_mem_of_inner_eq_zero (hs _ (starProjection_apply_mem ..))
      intro z hz
      rw [← comm,← map_sub,hu.inner_left]
      exact starProjection_inner_eq_zero _ _ (hs _ hz)
    rw [e,← comm,hu.inner]

private lemma irred (hd : DenseRange j) (hne : Nontrivial H)
    (pure : Pure (π := π) fun x y => ⟪j x,j y⟫_ℂ) : H.Irred := by
  refine ⟨hne, fun S hc hs => ?_⟩
  have : CompleteSpace S := hc.completeSpace_coe
  have ho : H.Stable Sᗮ := by
    intro g x hx y hy
    rw [hu.inner_right]
    exact hx _ (hs _ hy)
  obtain ⟨r,he⟩ := pure _ _ (positive hu j comm hs) (positive hu j comm ho) (by
    ext x y : 2
    rw [Pi.add_apply,Pi.add_apply,← inner_add_left,starProjection_add_starProjection_orthogonal])
  have e : ∀ x y : H, ⟪S.starProjection x,y⟫_ℂ = r • ⟪x,y⟫_ℂ :=
    hd.induction_on₂ (isClosed_eq (by fun_prop) (by fun_prop))
      (fun x y => congrFun (congrFun he x) y)
  have p x : S.starProjection x = (r : ℂ) • x :=
    ext_inner_right ℂ fun y => by rw [e, inner_smul_left]; simp
  by_cases hr : (r : ℂ) = 0
  · exact .inl (bot_unique fun x hx => show x=0 by
      rw [← starProjection_eq_self_iff.mpr hx,p,hr,zero_smul])
  · exact .inr (top_unique fun x _ => (S.smul_mem_iff hr).mp (by
      rw [← p]; exact starProjection_apply_mem ..))

omit hu comm

public theorem detect [IsTopologicalGroup G]
    (hc : ∃ x : ℕ → π, span ℂ (range x) = ⊤)
    (hu : π.Unitarizable) {v : π} (hv : v ≠ 0) :
    ∃ H : HilbRep G, H.Unitary ∧ H.Irred ∧ ∃ T : π.Hom H.sm, T v ≠ 0 := by
  obtain ⟨x,hx⟩ := hc
  obtain ⟨K,hk,pure,ne⟩ := exists_pure x hx hu hv
  obtain ⟨H,j,hd,comm,hj⟩ := HilbRep.exists_completion π.ρ hk.core (fun x y => by
    apply IsLocallyConstant.continuous
    intro s
    exact π.locallyConstant_ρ x {z | (K (z-y) (z-y)).re ∈ s})
    (fun g => ⟨1, zero_lt_one, .of_forall fun g y => by
      change (K _ _).re ≤ _ * (K y y).re
      rw [one_mul,hk.invariant]⟩)
  change ∀ x y, _ = K x y at hj
  have u : H.Unitary := fun g y => hd.induction_on y (isClosed_eq (by fun_prop) (by fun_prop)) (by
    intro x
    rw [comm]
    simp_rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hj, hk.invariant])
  have h : j v ≠ 0 := mt inner_self_eq_zero.mpr (by rw [hj]; exact ne)
  refine ⟨H,u,irred u j comm hd ⟨_,_,h⟩ ?_, H.smLift j (fun g x => (comm g x).symm), ?_⟩
  · simp_rw [hj]; exact pure
  · intro hz
    exact h ((congrArg H.smVal hz).trans (map_zero _))

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Separation
