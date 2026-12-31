module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Blind
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SlotTheorem

/-!
# Scalar setting
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


variable {B : Base} [B.R.NeutralTensor]
variable {L : ℝ} {t : Tape B.P L}

structure Spring (B : Base) [B.R.NeutralTensor] {L} (t : Tape B.P L) where
  M : PrimeMotion B.P Unit
  ph : (t.trivialLabel Unit).Phase M
  full : t.Full
  keeper : t.uses = univ → M = B.P.scalarMotion
  read : ReadsAll B
  slots : Jet.SlotTheorem (t.trivialLabel Unit) M.sample

namespace Spring
variable (r : Spring B t) (Z : Gate L)

theorem action : r.M.sample.Action :=
  (r.read.reads r.M r.ph.motion r.ph.horizon).action

def send {A : B.R.N} (X : NC A) :=
  Jet.slotJet (t.trivialLabel Unit) r.M.sample Z.1 Z.2 (B.R.ofN A) X

theorem core {A : B.R.N} {X : NC A} (h : Member B.D A X) :
    r.M.sample.Core (B.R.ofN A) X := r.read.blind _ h

end Spring

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
