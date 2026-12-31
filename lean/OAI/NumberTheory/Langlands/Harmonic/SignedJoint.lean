module

public import OAI.NumberTheory.Langlands.Harmonic.MParity

/-!
# P3 rem:real — compatibility with joint action
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Harmonic

open Function
open scoped _root_.TensorProduct

variable {K : Type*} [Group K] [TopologicalSpace K]
    (H : Harmonic K) {A B : OpenSubgroup K}
    {X Y : FRep ℂ (TimeGroup B)}
    (c : X ≃ₗ⋆[ℂ] Y) (hc : ∀ g, Semiconj c (X.ρ g) (Y.ρ g))
    {Δ : Type*} [Group Δ] {π : TimeGroup B →* Δ}
    {σ τ : FRep ℂ Δ}
    (s : σ ≃ₗ⋆[ℂ] τ) (hs : ∀ g, Semiconj s (σ.ρ g) (τ.ρ g))

def tensorAnti (π : TimeGroup B →* Δ) :
    X.tensor (σ.comp π) ≃ₗ⋆[ℂ] Y.tensor (τ.comp π) :=
  TensorProduct.congr c s

theorem tensorAnti_tmul (π : TimeGroup B →* Δ) (x : X) (y : σ) :
    tensorAnti c s π (x ⊗ₜ[ℂ] y) = c x ⊗ₜ[ℂ] s y :=
  TensorProduct.congr_tmul ..

include hc hs in
theorem tensorAnti_commutes (π : TimeGroup B →* Δ) (g) :
    Semiconj (tensorAnti c s π) ((X.tensor (σ.comp π)).ρ g)
      ((Y.tensor (τ.comp π)).ρ g) := by
  intro z
  induction z using TensorProduct.inductionOn with
  | add _ _ i j => simp [i,j]
  | tmul x y =>
    change TensorProduct.congr c s (TensorProduct.map (X.ρ g) (σ.ρ (π g)) _) =
      TensorProduct.map (Y.ρ g) (τ.ρ (π g)) (TensorProduct.congr c s _)
    rw [TensorProduct.map_tmul, TensorProduct.congr_tmul,
      TensorProduct.congr_tmul, TensorProduct.map_tmul, hc g x, hs _ y]

theorem tensorAnti_sq (c : X ≃ₗ⋆[ℂ] X) (s : σ ≃ₗ⋆[ℂ] σ)
    (π : TimeGroup B →* Δ) (ε δ : ℂ)
    (hx : ∀ x, c (c x) = ε • x) (hy : ∀ y, s (s y) = δ • y) (z) :
    tensorAnti c s π (tensorAnti c s π z) = (ε * δ) • z := by
  induction z using TensorProduct.inductionOn with
  | add _ _ i j => simp [i,j]
  | tmul x y =>
    rw [tensorAnti_tmul, tensorAnti_tmul, hx, hy, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, smul_smul]

variable {h : A ≤ B} (he : π.ker = (TimeGroup.subincl h).toMonoidHom.range)
    (hp : Surjective π) {t u : ℝ} (hu : -t = u)

/-- Conjugating the deck-equivariant maps: `f ↦ MAnti c ∘ f ∘ s⁻¹`. -/
def deckAnti :
    σ.ρ.IntertwiningMap (H.MDesc 1 X t he hp) ≃ₗ⋆[ℂ]
    τ.ρ.IntertwiningMap (H.MDesc 1 Y u he hp) :=
  AntiHom.equiv _ _ _ _ s _ hs (H.MAnti_desc c hc he hp hu)

theorem deckAnti_apply (f x y) :
    H.deckAnti c hc s hs he hp hu f (s y) (c x) = H.quat.J (f y x) := by
  rw [deckAnti, AntiHom.equiv_apply, LinearEquiv.symm_apply_apply,
    MAnti_apply, LinearEquiv.symm_apply_apply]

theorem MJoint_apply (f x y) :
    H.MJoint 1 X t he hp σ f (x ⊗ₜ[ℂ] y) = f y x := by
  exact FlowRep.joint_apply he hp X.ρ
    (((H.base 1).timeTwist (Complex.I * (t : ℂ))).resTime B).rep σ.ρ f x y

theorem MJoint_anti (f) :
    H.MAnti (tensorAnti c s π) (tensorAnti_commutes c hc s hs π) hu
        (H.MJoint 1 X t he hp σ f) =
      H.MJoint 1 Y u he hp τ (H.deckAnti c hc s hs he hp hu f) := by
  refine DFunLike.ext _ _ fun z => ?_
  induction z using TensorProduct.inductionOn with
  | add _ _ i j => rw [map_add, map_add, i,j]
  | tmul x y =>
    obtain ⟨x,rfl⟩ := c.surjective x
    obtain ⟨y,rfl⟩ := s.surjective y
    rw [MAnti_apply, MJoint_apply, deckAnti_apply, ← tensorAnti_tmul _ _ π,
      LinearEquiv.symm_apply_apply, MJoint_apply]

end OAI.NumberTheory.Langlands.Harmonic
