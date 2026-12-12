module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TemplateLaws
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Pairing

/-!
# Admissibility consequence from just one width

A supplement especially for *p-adic Schanuel* Prop 7.3.
Single-register metric at a single positive rate suffices for FlagTemplateLaws.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests

open Screen

structure AdmissibleTracks [OperatorBounds] {ι : Type} (C : PriceSystem ι) (X : Safe C.mood) : Prop where
  frame {a b : ℝ} (h : a ≤ b) : (live C).InFrame (Track.curtainAt X a b)
  win : (∀ a b c d : ℝ, a ≤ b → c ≤ d →
    dist ((live C).view (Track.curtainAt X a b)) ((live C).view (Track.curtainAt X c d)) ^ 2 =
      X.rate / 2 * ((a - c)^2 + (b - d)^2)) → FlagTemplateLaws C

def FlagAdmissibility : Prop :=
  OperatorBounds ∧ ∀ [OperatorBounds] {ι : Type} {C : PriceSystem ι} {b v} {L : ℕ}, Pairing C b v →
    C.fire.Allows L → 1 < L →
    ∀ {X : Safe C.mood}, X.Warm → 0 < X.rate → AdmissibleTracks C X

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
