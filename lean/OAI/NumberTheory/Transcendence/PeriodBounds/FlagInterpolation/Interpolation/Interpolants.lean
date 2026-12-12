module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.DiskAssignment


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.TransverseCharts

open Filter Set Metric
open scoped Topology Matrix.Norms.Frobenius Alphabet
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

variable {Ω : Type}

open LimitStates

/-- Constant length on a disk family. -/
def Level [Digit] [Arena.Facts] {B : Batch Ω} {X : Ω → Type}
    [∀ ω, Alphabet (X ω)] [∀ ω, AddCommGroup (X ω)]
    (R : Ω → ℝ) (x : (Ω → ℂ) → Obj B X) : Prop :=
  ∀ z w, (∀ᶠ ω in B.U, ‖z ω‖ ≤ R ω) → (∀ᶠ ω in B.U, ‖w ω‖ ≤ R ω) →
    (x z).length = (x w).length

/-- Claim 9.6, allowing varying radius. -/
def Mixer : Prop :=
  ∃ _ : Arena.Facts, ∀ [Digit] {Ω} {B : Batch Ω} {X : Ω → Type}
    [∀ ω, Alphabet (X ω)] [∀ ω, AddCommGroup (X ω)]
    {R : Ω → ℝ} {x y : (Ω → ℂ) → Obj B X} {l u : ℝ},
    (∀ ω, 0 ≤ R ω) → l ≤ u →
    FillsOn l u R x → FillsOn l u R y →
      (Level R (x ⊓ y) → FillsOn l u R (x ⊓ y)) ∧
      (Level R (x ⊔ y) → FillsOn l u R (x ⊔ y))

/-- Stability at finer scales, and inclusion of the cited circles.
Finer exponent C' here called d; c is an exponent for the disk radius,
e.g. c=0.8. -/
def Guard : Prop :=
  ∃ _ : Arena.Facts, ∀ [Digit] {Ω} {B : Batch Ω}
    {t} {L : Lamp B t} {K : LogScale B.U} {ξ N C} (_ : L.Mobile K N ξ C)
    {S : LogScale B.U} {b c d} (_ : Pitch K b S)
    (_ : b < 1) (_ : c ≤ 1) (_ : C < d) (_ : 0 < d),
    let R := fun ω => Real.exp (-c * S.height ω)
    let r := fun ω => Real.exp (-d * K.height ω)
    (∀ᶠ ω in B.U, Real.exp (-S.height ω) ≤ R ω ∧ r ω ≤ R ω) ∧
    ∀ {I : Type} [Fintype I] [DecidableEq I]
      (w : I → ℤ) (H : Ω → Region)
      {F : Ω → ℂ → Tape ℂ I} {G : Tape (UltraGerm B.U ℂ) I}
      (_ : Scene B.U N F) (_ : Fits N G)
      (p : ∀ ω, ℂ → B.arena ω (Labels ((H ω).all (I × Bool)))),
      (∀ z : Ω → ℂ, (∀ᶠ ω in B.U, ‖z ω‖ ≤ R ω) →
        Raw.Shows (fun ω => p ω (z ω))
          (L.obj H (.two w (fuse B.U fun ω => F ω (z ω)) G))) →
      ∀ z : Ω → ℂ, (∀ᶠ ω in B.U, ‖z ω‖ ≤ r ω) →
        Raw.sq (B := B) (fun ω => p ω (z ω)) (fun ω => p ω 0) = 0

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.TransverseCharts
