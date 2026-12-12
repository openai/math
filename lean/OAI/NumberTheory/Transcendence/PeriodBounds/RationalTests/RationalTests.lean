module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.VaryingBenchmark
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TemplateLaws

/-!
# From rational top tests at a single width

Like FlagTests.Trial and AdmissibleTracks (adapting these).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.MarkedLines

open FlagTests OAI.NumberTheory.Transcendence.Schanuel
open ShiftedLattice FlagTests.Screen

section

variable [OperatorBounds] {ι : Type} (C : PriceSystem ι) (n : ColdModel C.mood)
variable (X : Safe C.mood) (g : ∀ i, AddCommGroup (X i))

def Top : Prop :=
  ∀ b u t : ℚ,
    dist ((live C).view (Track.signedAt X g b u))
      ((live C).view (Track.signedAt X g b t)) ^ 2 =
      X.rate / 2 * ((u : ℝ) - t) ^ 2

def Costs : Prop :=
  ∀ b u t s : ℚ,
    let x := Track.signedAt X g b u
    let y := Track.signedAt X g b t
    call (n.screen.view x) (n.screen.view y) s =
      call ((live C).view x) ((live C).view y) s

end

def Claim : Prop :=
  OperatorBounds ∧ ∀ [OperatorBounds] {ι : Type} {C : PriceSystem ι} {n v L}, PairingV C n v →
    C.fire.Allows L → 1 < L →
    ∀ {X : Safe C.mood} {g}, X.Warm → 0 < X.rate →
      Top C X g ∨ Costs C n X g →
      FlagTemplateLaws C

end OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.MarkedLines
