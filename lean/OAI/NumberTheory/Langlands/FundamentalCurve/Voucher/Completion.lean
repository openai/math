module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Tape
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.NoDiscount

/-! # Exact prices and fullness -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Voucher

open ArithmeticIntersections Arith Jet
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.Ambient]
variable {l : t.Label G} {m : PrimeMotion P G}
local notation "S" => m.D.sub.stage false
local notation "J" => m.atSlot false l

variable {I : Type} {U : UFrame I} {k : Kit l m} {B : Batch I k}
variable {T : Arith} {Q : PrimePlaces T} {a : Passage U (fun _ => R) T}
variable [PNT.PrimeTheorem] [HaveTapeTransfer] [ModesTheory.{0}]

namespace Session

variable [GoodModelAPI] [HaveTapeDepth] [Ambient T]

theorem complete (s : Session B a Q) :
    (∀ A w, (s.dst A w).deg = (t.S A w).deg) ∧ s.tape.Full := by
  have := k.ambient
  exact k.tape.no_discount s.valid rfl k.mult k.full s.discount s.fair

end Session
end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
