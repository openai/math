module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Note
public import OAI.NumberTheory.Langlands.FundamentalCurve.WireMatch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpotAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Trek

/-! Absorbing ends of a move into spectator -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
open ArithmeticIntersections Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  [B.Valid] [Spot B.R] {L : T.Level} [L.WindowDepth] [HaveMatch]
  {X Y : B.R.NG} {A D : L.H.Bundle} {p e : L.CompactPt → ℝ} {b : ℝ}

theorem Move.loop (h : L.Move (L.wire X) (L.wire Y) p e b) :
    ∃ A : L.H.Bundle, L.Move A A p e b := by
  obtain ⟨W,pos,⟨i⟩⟩ := L.match_wire h.rank
  exact ⟨_, (h.wr pos).post i.symm⟩

theorem Move.watch (r : A.rank = D.rank)
    (h₁ : L.Move (L.wire X) A 0 e b)
    (h₂ : L.Move (L.wire Y) D p e b) :
    ∃ W : L.H.Bundle, 0 < W.rank ∧ L.Move (A.tensor W) (D.tensor W) p (e+e) (b+b) := by
  obtain ⟨W,pos,⟨i⟩⟩ := L.match_wire (h₁.rank.trans (r.trans h₂.rank.symm))
  refine ⟨L.wire W,pos,?_⟩
  simpa only [neg_zero,zero_add] using
    (h₁.wr pos).symm.trans ((h₂.wr pos).pre i)

