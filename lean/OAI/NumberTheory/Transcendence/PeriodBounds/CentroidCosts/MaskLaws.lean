module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.BottomRays
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.CenterLimits
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.OriginalSpaces

/-!
# Mask laws (*Arithmetic estimates* F.20; also *p-adic Schanuel*)

Statement. Speeds already immediate from flask calibration,
see Reference.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThermalInput
open OAI.NumberTheory.Transcendence.Schanuel Circuit CAT GateCosts
open scoped NNReal

section
variable [InterpolationSystem] [Digit]
    (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]
    (n : ℕ) (X A Q : Type) [Finite X] [Nonempty X] [Finite A] [AddCommGroup A]
    [Finite Q] [Nonempty Q]
    (D : ℝ)

structure BottomLaws (hD : 0 ≤ D) : Prop where
  speed {C Z : Type} [Finite C] [Nonempty C] [Finite Z] [Nonempty Z] (d : C × Z ≃ X × A × A) :
    (F.floorRay n X A Q hD d).speed = F.unit n * √(width Z)
  independent {C Z C' Z' : Type} [Finite C] [Nonempty C] [Finite Z] [Nonempty Z]
      [Finite C'] [Nonempty C'] [Finite Z'] [Nonempty Z']
      (d : C × Z ≃ X × A × A) (d' : C' × Z' ≃ X × A × A) (e : Z ≃ Z')
      (h : ∀ v, (d'.symm v).2 = e (d.symm v).2) :
    F.floorRay n X A Q hD d = F.floorRay n X A Q hD d'
  absorb (s : X → A) (d : ((X × A) × A) ≃ (X × A × A)) (π : Equiv.Perm (X × A))
      (hd : ∀ x a b, d.symm (x,a,b) = (π (x,b), a + s x)) :
    F.backdrop n Q (F.display n d (F.flask n (X × A) (-D) 0) (F.flask n A 1 1)) =
      loopKnot F n Q D s ⊠ F.blank n A D
  transport (τ : Equiv.Perm (X × A × Q)) (u : Equiv.Perm X) (f : X → A) (M : A ≃+ A)
      (hτ : ∀ x a q, τ (x,a,q) = (u x, f x + M a, q)) :
    (F.bottomRay n X A Q hD 0 (.refl A)).map (isometry_run (F.mapG n τ ⨷ idG)) =
      F.bottomRay n X A Q hD (fun x => -f (u.symm x)) M.toEquiv
  knot (α : X → A) (U : Equiv.Perm A) (s : X → A) :
    (F.bottomRay n X A Q hD α U).flow (1+D).toNNReal (loopKnot F n Q D s ⊠ F.blank n A D) =
      F.classic n Q D s ⊠ F.blank n A D
  boundary (α : X → A) (U : Equiv.Perm A) (s : Circle → X → A) :
    let x ζ := loopKnot F n Q D (s ζ)
    let y ζ := F.classic n Q D (s ζ)
    let b := F.blank n A D
    let x' ζ := x ζ ⊠ b
    let y' ζ := y ζ ⊠ b
    let r := F.bottomRay n X A Q hD α U
    ThetaGates.Simple x ∨ ThetaGates.Simple x' →
    ThetaGates.Simple x ∧ ThetaGates.Simple x' ∧ ThetaGates.Simple y ∧ ThetaGates.Simple y' ∧
    ThetaGates.center x' = ThetaGates.center x ⊠ b ∧
    ThetaGates.center y' = ThetaGates.center y ⊠ b ∧
    r.flow (1+D).toNNReal (ThetaGates.center x') = ThetaGates.center y' ∧
    r.flow (1+D).toNNReal (ThetaGates.center x ⊠ b) = ThetaGates.center y ⊠ b ∧
    ∀ t : ℝ≥0,
      r.flow t (ThetaGates.center x') ∈ Set.range (F.backdrop n Q) ∧
      ∀ ζ, r.flow t (x' ζ) ∈ Set.range (F.backdrop n Q)

end

/-- Mask lemma family. -/
class Bottoms : Prop where
  laws [InterpolationSystem] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]
    (n : ℕ) (X A Q : Type) [Finite X] [Nonempty X] [Finite A] [AddCommGroup A]
    [Finite Q] [Nonempty Q] {D : ℝ} (hD : 0 ≤ D) :
    F.BottomLaws n X A Q D hD

end OAI.NumberTheory.Transcendence.PeriodBounds.ThermalInput
