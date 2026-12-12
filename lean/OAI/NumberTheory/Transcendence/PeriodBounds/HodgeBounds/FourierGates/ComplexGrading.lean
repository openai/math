module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.Chop
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.LocalTests

/-!
# ComplexGrading tuning of optical tests

Variant of `Tuning`: even comparing distances across two
completely different setups (a common strip bound and
tests on the *normalized* volume differences).
Also note that the volumes are separately finite.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
open OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice VolumeComparison
open MeasureTheory Set

/-- Test readout. d = gauge/R. C: call scaled by R. -/
structure Color where
  d : ℝ
  C : ℝ → ℝ

/-- Payload for bounded-law calls. -/
structure Color.Fixed (L : ℝ) (u : Color) : Prop where
  nonneg : 0 ≤ u.d
  lip : LipschitzWith 1 u.C
  moment : u.d ^ 2 = L^2 - 2*L * u.C (-L) + 2 * ∫ t in Ioc (-L) L, u.C t

structure Color.Close (L ε : ℝ) (u v : Color) : Prop where
  calls : ∀ t ∈ Icc (-L) L, |u.C t - v.C t| ≤ ε
  moment : |u.d ^ 2 - v.d ^ 2| ≤ ε
  gauge : |u.d - v.d| ≤ ε

section
variable {K ι : Type} [Field K] [OperatorBounds] {F : Pod ι} {a : PrescribedBranch K} {w : Board ι} {X : Reg ι}

def Optic.color (o : Optic F a w X) (R : ℝ) : Color where
  d := o.gauge / R
  C t := call o.I o.ref (t * R) / R
end

structure ComplexGrading : Prop where
  volume {K ι : Type} [Field K] [OperatorBounds] {F : Pod ι} {a : PrescribedBranch K} {w : Board ι} {X : Reg ι}
    (o : Optic F a w X) (v : Option ℝ) :
    ∃ b : ℝ, vol (o.U v) = liftH b
  fixed {K ι : Type} [Field K] [OperatorBounds] {F : Pod ι} {a : PrescribedBranch K} {w : Board ι} {X : Reg ι}
    (o : Optic F a w X) (R M : ℝ) :
    0 < R → o.L ≤ M*R → o.Facts → Color.Fixed (2*M) (o.color R)
  compare {L ε : ℝ} (S : Set ℝ) : 0 ≤ L → 0 < ε → Icc (-L) L ⊆ closure S →
    ∃ (s : Finset ℝ) (δ : ℝ), (s : Set ℝ) ⊆ S ∧ 0 < δ ∧
      ∀ (u v : Color), Color.Fixed L u → Color.Fixed L v →
        (∀ x ∈ s, |u.C (-x) - v.C (-x)| ≤ δ) →
          Color.Close L ε u v

open Circuit Pitch.Stock

/-- Companion reading issue:
arbitrary branch reorderings preserve windows, i.e.
commute with the window operations.
Even when P varies the windows are still chops
and the branch factor still on the tail. -/
def SideStep : Prop :=
  ∀ {ι : Type} [OperatorBounds] [Stabilize.{1,1}] {F : Pod ι} {c : Pitch F} {s : c.Stock}
    {A B X Y : Safe F.C.mood} (op : Chop F A B) (g : X ⇝ Y) (x : s.P (A ◇ X)),
      op.act ((table F.C c.l).gate (idG ⨷ g) x) =
        (table F.C c.l).gate (idG ⨷ g) (op.act x)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
