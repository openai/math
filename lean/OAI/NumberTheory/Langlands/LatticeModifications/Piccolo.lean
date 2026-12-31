module

public import OAI.NumberTheory.Langlands.PerformanceAnnual
public import OAI.NumberTheory.Langlands.LatticeModifications.Roll.LiveRide
public import OAI.NumberTheory.Langlands.LatticeModifications.PerformanceRegalia

/-!
# Piccolo

Screening criterion through annual actions. Unlike Regalia, the
live output here can be e.g. a subquotient, so long as spectator
rides lift there. This is for calibration, not full tinsel strength.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open PIT

variable {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]

structure PIT.Folio.Playful {I D ι : Type} [AddCommGroup D] {M : Machine I}
    [Serre.Available.{0}]
    (F : Folio M D ι) (k : Bench.Cart M.bench N) (L : Lab ι) : Prop where
  open' : F.Open
  production : ∃ b, F.bill.Production L b
  voice (m) : F.hedge.Voice ((F.bill.scene L).gen m).trace
  annual : ∃ (H : I → Heart) (w : Annual H N)
      (f : AF F.reader.heart.C (Heart.step F.U H).C),
    w.Sound ∧ f.Scales 1 ∧
    Nonempty (F.roll.LiveRide (open'.clear.cart F.eff k) f (w.stage F.U))

class PiccoloLaw (N : Ac.{0}) [Tensor N] [Abel N] [Measured N] : Prop where
  patron {I D ι : Type} [AddCommGroup D] {M : Machine I} {F : Folio M D ι}
    [Serre.Available.{0}] [F.U.CI]
    {k : Bench.Cart M.bench N} {L : Lab ι} :
    F.Playful k L → ∀ m, ∃ e, F.Patron k L m e

end OAI.NumberTheory.Langlands.LatticeModifications
