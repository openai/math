module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Roof
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.TapeFlip
public import OAI.NumberTheory.Langlands.FundamentalCurve.Slot.Relay

/-!
# Switching board

A variant of PriorKit (no invariance); and a board of them, one per roof cell.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape

open ArithmeticIntersections Arith Filter _root_.MeasureTheory Slot
open scoped Ac

attribute [local implicit_reducible] NNReal.toReal

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
    {r : ℝ} {t : Tape B.P r} {l : t.Label L.K} {hl : L.IsTape l}
    {E X Y : B.R.N} {w u : NNReal}
    {q p : Nat.Primes} {χ : L.CompactPt} {δ : ℝ}
    {f g H : Profile L.K}

structure Switch [RankQuotients.{0}] (hl : L.IsTape l) (χ : L.CompactPt) (E : B.R.N) where
  Z : B.R.N
  α : Mor E Z
  β : Mor E Z
  P : L.unary.pred Z
  Q : L.unary.pred Z
  K : L.unary.pred Z
  compl : IsCompl P Q
  split : Split L.unary.toRawPP β K
  compl' : IsCompl (χ.residue P) (χ.residue Q)
  capture : L.unary.map α ⊤ ≤ χ.residue P
  split' (e) (d) : Split (L.evalRead χ.label e d).toRawPP β ((L.evalRead χ.label e d).sp K)
  target : Profile L.K
  rect {w : NNReal} (f) (hw : (target + f).mass ≤ w) :
    L.unary.ten.rect (hl.kernel w f) P ≤ hl.backside w (target + f) K
  bound : ℝ
  upper (e) (d) : (L.evalRead χ.label e d).mark bound _ ≤
    (L.evalRead χ.label e d).sp K ⊔ (L.evalRead χ.label e d).map α ⊤

variable [RankQuotients.{0}]

structure Switchboard (hl : L.IsTape l) (χ : L.CompactPt) (H : Profile L.K) (δ : ℝ)
    extends Fan χ L.K where
  Q : Profile L.K
  F : Profile L.K
  E : B.R.N
  pos : 0 < L.unary.mass E
  Q_mass : Q.mass = H.mass
  le : F ≤ H
  close : H.mass - F.mass ≤ δ
  sw : Fin n → Switch hl χ E
  target_eq (i) : (sw i).target = toFan.part i F
  cost (x) : (sw (cell x)).bound ≤ Q.fiber χ x + 3 * δ

def Switch.op (k : Switch hl χ E) (g : Profile L.K) :
    L.unary.pred (bip (hl.tight g ⊗ₒ E) (hl.tight g ⊗ₒ E)) :=
  relay L.unary.toRawPP (hl.tight g ◁ₐ k.α) (hl.tight g ◁ₐ k.β)
    (L.unary.ten.lcyl _ k.P) (L.unary.ten.lcyl _ k.Q)
    (hl.backside g.tightWidth g k.K)

namespace Switchboard
variable (b : Switchboard hl χ H δ) (g : Profile L.K)

def den (i : Fin b.n) :=
  L.unary.ten.cyl b.E (hl.kernel g.tightWidth (b.part i g))

def factor (i : Fin b.n) :=
  (b.sw i).op g ⊔ L.unary.map bip.inr (b.den g i)

def op :=
  Finset.univ.inf (b.factor g)

end Switchboard
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape
