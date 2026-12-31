module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Batch

/-! # Wall integrability principle -/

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

/-- No escape: each wall sequence is uniformly integrable. -/
class WallUI : Prop where
  wall_ui
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [IsCompactLie G]
    {L : ℝ}
    {R : Arith} {P : PrimePlaces R} {t : Tape P L}
    [R.Ambient]
    {l : t.Label G} {m : PrimeMotion P G}
    {I : Type} {U : UFrame I} {k : Kit l m} {B : Batch I k}
    (h : B.Live U) (A w) : UI U (B.wall A w)

end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
