module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.PairingSongs
public import OAI.NumberTheory.Langlands.OrbitsRestrict

/-! Enlarge physical rows and moves. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith Filter _root_.Topology
open scoped CompactlySupported

open ED
variable [Division] {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid]
  [HaveSpectrum] {L M : T.Level}

structure Crescendo (i : L ≤ M) (F : L.H.Bundle → M.H.Bundle) : Prop where
  walk {A C p e b} : L.Move A C p e b →
    M.Move (F A) (F C) (p ∘ restrictCompactPt i) (e ∘ restrictCompactPt i) b
  row {D : Diagram Unit L.H.B} : L.hScalar.Horizontal D → ∃ D', M.hScalar.Horizontal D' ∧
    (∀ a, D' a = F (D a)) ∧
    ∀ (x : L.height) (y : M.height), x.val = y.val → L.rowDefect D 1 x = M.rowDefect D' 1 y

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
