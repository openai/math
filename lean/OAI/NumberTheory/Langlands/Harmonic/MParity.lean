module

public import OAI.NumberTheory.Langlands.XParity
public import OAI.NumberTheory.Langlands.HarmonicDescent

/-!
# Parity on multiplicity spaces

Paper 02 fc:flow:parity and paper 03 rem:real.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Harmonic

open Analysis.Langlands

open TimeGroup Function Module
open Complex (I)

variable {K : Type*} [Group K] [TopologicalSpace K]
    (H : Harmonic K) {B : OpenSubgroup K}

private abbrev tw (B : OpenSubgroup K) (t : ℝ) :=
  (((H.base 1).timeTwist (I * t)).resTime B).rep

private theorem J_tw (B : OpenSubgroup K) {t u : ℝ} (h : -t = u) (g) :
    Semiconj H.quat.J (H.tw B t g) (H.tw B u g) := by
  subst u
  intro x
  change H.quat.J (timeExp (I * t) _ • H.ρ _ x) =
    timeExp (I * ((-t : ℝ) : ℂ)) _ • H.ρ _ (H.quat.J x)
  rw [map_smulₛₗ, H.commute]
  simp [timeExp_apply, ← Complex.exp_conj]

variable {X Y : FRep ℂ (TimeGroup B)}

section

variable (c : X ≃ₗ⋆[ℂ] Y) (hc : ∀ g, Semiconj c (X.ρ g) (Y.ρ g)) {t u : ℝ}

@[no_expose] def MAnti (h : -t = u) :
    H.M 1 B X t ≃ₗ⋆[ℂ] H.M 1 B Y u :=
  AntiHom.equiv _ _ _ _ c H.quat.J.toLinearEquiv hc (H.J_tw _ h)

theorem MAnti_apply (h : -t = u) (m x) :
    H.MAnti c hc h m x = H.quat.J (m (c.symm x)) := by
  unfold MAnti
  exact AntiHom.equiv_apply ..

end

theorem MAnti_sq (c : X ≃ₗ⋆[ℂ] X) (hc : ∀ g, Function.Commute c (X.ρ g))
    (ε : ℂ) (hε : ε * ε = 1) (hc' : ∀ x, c (c x) = ε • x) :
    let e := H.MAnti c hc neg_zero
    ∀ m, e (e m) = -ε • m :=
  AntiHom.equiv_sq X.ρ (H.tw B 0) c H.quat.J.toLinearEquiv hc
    (H.J_tw _ neg_zero) ε hε hc' H.quat.sq

theorem M_dual (hX : X.UNITARY) (hY : X.dual.Iso Y) (t : ℝ) :
    finrank ℂ (H.M 1 B X t) = finrank ℂ (H.M 1 B Y (-t)) := by
  obtain ⟨c, hc⟩ := hX.anti_dual hY
  exact AntiHom.finrank_eq (H.MAnti c hc rfl)

theorem M_even (c : X ≃ₗ⋆[ℂ] X) (hc : ∀ g, Function.Commute c (X.ρ g)) (hi : Involutive c) :
    Even (finrank ℂ (H.M 1 B X 0)) :=
  AntiHom.even _ _ c H.quat.J.toLinearEquiv hc (H.J_tw _ neg_zero) hi H.quat.sq

theorem M_even_symmetric (hX : X.UNITARY) (D : X →ₗ[ℂ] X →ₗ[ℂ] ℂ)
    (hD : ∀ x y, D x y = D y x) (hDi : Injective D)
    (hρ : ∀ g x y, D (X.ρ g x) (X.ρ g y) = D x y) :
    Even (finrank ℂ (H.M 1 B X 0)) :=
  AntiHom.even_symmetric _ H.quat.J.toLinearEquiv (H.J_tw _ neg_zero)
    H.quat.sq hX D hD hDi hρ

variable (c : X ≃ₗ⋆[ℂ] Y) (hc : ∀ g, Semiconj c (X.ρ g) (Y.ρ g))
  {Δ : Type*} [Group Δ] {π : TimeGroup B →* Δ}
  {A : OpenSubgroup K} {h : A ≤ B}
  (he : π.ker = (subincl h).toMonoidHom.range) (hs : Surjective π)

theorem MAnti_desc {t u} (hu : -t = u) (g) :
    Semiconj
      (H.MAnti (X := X.comp (subincl h).toMonoidHom) (Y := Y.comp (subincl h).toMonoidHom)
        c (fun _ => hc _) hu)
      (H.MDesc 1 X t he hs g) (H.MDesc 1 Y u he hs g) := by
  obtain ⟨g, rfl⟩ := hs g
  intro m
  refine Representation.IntertwiningMap.ext (LinearMap.ext fun x => ?_)
  obtain ⟨x, rfl⟩ := c.surjective x
  simp only [Representation.IntertwiningMap.toLinearMap_apply]
  erw [MAnti_apply, MDesc_apply, MDesc_apply, MAnti_apply]
  erw [c.symm_apply_apply, ← hc _ x, c.symm_apply_apply]
  exact H.J_tw _ hu _ _

end OAI.NumberTheory.Langlands.Harmonic
