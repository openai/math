module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.CompactStage
public import OAI.NumberTheory.Langlands.TapeMarkers
import OAI.NumberTheory.Langlands.BaseAmbient

/-! Lower and upper at a tape kernel. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape

-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal
open _root_.MeasureTheory
open ArithmeticIntersections Arith _root_.Filter
open scoped Ac _root_.Topology

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
    {r : ℝ} {t : Tape B.P r} {l : t.Label L.K} (hl : L.IsTape l)
    {X Y : B.R.N} {w u : NNReal}
variable {v : Option Nat.Primes} {d : L.CompactPt → ℝ}

variable [HaveCompactRead] [HaveMixed] [WindowCore] [HaveCanSpec]
    [B.Valid] [T.Valid]


variable [ChamberGrade]
variable {p : Nat.Primes} (hp : p ∈ t.uses) (e : (B.compact (some p)).Eval) (d : ℝ)
    {C : Box r} {f : Profile L.K} (hf : f ≤ C.profile) (le : u ≤ w)

local notation "S" => L.evalRead (some p) e d

include hp hf le

theorem compact_lower (fit : f.mass ≤ w) :
    (S).map (hl.rad p u w) ⊤ ≤ (S).sp (hl.kernel w f) ⊔
      (S).mark (C.lowerDepth p (w-u)) _ := by
  unfold evalRead
  rw [WinRead.chamber_sp, hl.onWires.incl_kernel]
  exact (hl.jetSetup.slotLaws hl.full).tape_mark_lower hl.tape hp e
    (B.P.place p).canSpec hf le d u.property fit

theorem compact_upper [HaveTapeDepth] (fit : f.mass ≤ u) :
    (S).mark (C.upperDepth p (w-u)) _ ≤
      (S).sp (hl.kernel w f) ⊔ (S).map (hl.rad p u w) ⊤ := by
  unfold evalRead
  rw [WinRead.chamber_sp, hl.onWires.incl_kernel]
  exact (hl.jetSetup.slotLaws hl.full).tape_mark_upper hl.tape hp e
    (B.P.place p).canSpec hf le d fit

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape
