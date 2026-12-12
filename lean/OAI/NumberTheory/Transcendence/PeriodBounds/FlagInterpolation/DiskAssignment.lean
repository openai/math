module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagAssignment
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.AnalyticFlags

/-!
# Disk assignment interface

 Following *Arithmetic estimates* (§§5,9);
close also to OAI.NumberTheory.Transcendence.Schanuel.Growth.Disc.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter Matrix LimitStates
open scoped Alphabet

open Metric OAI.NumberTheory.Transcendence.Schanuel.CAT

variable {Ω : Type}

/-- A W disk at given caps and radius. -/
def Pool [Digit] {A : Arena} {X : Type} [Alphabet X] [AddCommGroup X]
    (l u R : ℝ) (p : ℂ → A X) : Prop :=
  WHolo p (closedBall 0 R) ∧ ∀ z ∈ closedBall 0 R, Arena.Caps l u (p z)

variable [Digit] [Arena.Facts] {B : Batch Ω} {t : Therm}

/-- A family has interpolating disks. -/
def FillsOn (l u : ℝ) (R : Ω → ℝ) {X : Ω → Type}
    [∀ ω, Alphabet (X ω)] [∀ ω, AddCommGroup (X ω)]
    (x : (Ω → ℂ) → Obj B X) : Prop :=
  ∃ p : ∀ ω, ℂ → (B.arena ω) (X ω),
    (∀ ω, Pool l u (R ω) (p ω)) ∧
    ∀ z, (∀ᶠ ω in B.U, ‖z ω‖ ≤ R ω) → Raw.Shows (fun ω => p ω (z ω)) (x z)

/-- *Arithmetic estimates* §5 disk conclusion for the assigning lamp.
Here stated on radius `exp (-c*S)` for every fixed `c > 0`
(including 0.8). Choose S of any pitch exponent strictly between
zero and one (including the splitting exponent).

Use on wide bands of bounded signal width; the narrowness
hypothesis expresses bounded width, in particular allowing
finite limiting positions for both endpoints.
-/
def Lamp.Slides (K : LogScale B.U) (N : ℕ) (L : Lamp B t) : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I]
    {M : ℕ} {w : I → ℤ} {H : Ω → Region}
    {F : Ω → ℂ → Tape ℂ I}
    {G : Tape (UltraGerm B.U ℂ) I}
    {b c : ℝ} {S : LogScale B.U},
    InScale M w → Wide B N M H → B.Narrow (fun ω => Word (H ω)) →
    Scene B.U N F → Fits N G →
    b ∈ Set.Ioo (0:ℝ) 1 → 0 < c → Pitch K b S →
    FillsOn t.l t.u (fun ω => Real.exp (-c * S.height ω))
      (fun z => L.obj H (.two w (fuse B.U fun ω => F ω (z ω)) G))

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
