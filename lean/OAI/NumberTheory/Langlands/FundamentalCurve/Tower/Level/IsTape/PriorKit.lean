module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.TapeFlip
public import OAI.NumberTheory.Langlands.FundamentalCurve.Slot.Relay

/-!
# A double slot kit for the prior shift

Width is represented simply on neutral tapes. A kit has an ambient
wire, two maps into it from the same source (target spectator),
a complementary pair of cuts there, and a third cut K (quotienting
by which the second map β is an isomorphism).

Setting: f ≤ g. The kit acts on the g-slot by first embedding by α,
projecting onto P (along Q), then *inside the g-jet* projecting back
along K onto β. Annoying feature: that first projection is on coefficients
alone, **not** applied inside the jet. Feature used for the prior:
we arrange a rectangle so this descends to a map from the f-slot.
It is this descended map we represent (`shift`).

Sharpness hypotheses to bound rank loss at a prime residue. P should
specialize to contain the image of α, so the intermediate projection
disappears. On windows require an upper depth bound for α modulo K.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape
open Slot
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal
open ArithmeticIntersections Arith Filter
open scoped Ac _root_.Topology

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
    {r : ℝ} {t : Tape B.P r} {l : t.Label L.K} (hl : L.IsTape l)
    {X Y : B.R.N} {w u : NNReal}
variable {q p : Nat.Primes} {f g : Profile L.K}

structure PriorKit (hl : L.IsTape l) where
  E : B.R.N
  Z : B.R.N
  α : Mor E Z
  β : Mor E Z
  P : L.unary.pred Z
  Q : L.unary.pred Z
  K : L.unary.pred Z
  compl : IsCompl P Q
  split : Split L.unary.toRawPP β K
  inv (a : L.K) : L.D.action.act (1,a) P = P ∧ L.D.action.act (1,a) Q = Q

namespace PriorKit
variable {hl} (k : PriorKit hl)

structure Fits (f g : Profile L.K) : Prop where
  le : f ≤ g
  rect {w : NNReal} (h : g.mass ≤ w) :
    L.unary.ten.rect (hl.kernel w f) k.P ≤ hl.backside w g k.K

structure Sharp [RankQuotients.{0}] (χ : L.CompactPt) (s : ℝ) : Prop where
  compl : IsCompl (χ.residue k.P) (χ.residue k.Q)
  captures : L.unary.map k.α ⊤ ≤ χ.residue k.P
  split (e) (d) :
    Split (L.evalRead χ.label e d).toRawPP k.β ((L.evalRead χ.label e d).sp k.K)
  upper (e) (d) :
    (L.evalRead χ.label e d).mark s _ ≤
      (L.evalRead χ.label e d).sp k.K ⊔ (L.evalRead χ.label e d).map k.α ⊤

/-- Relation at width `w`, premultiplying by `r` on the source. -/
def relation (w : NNReal) (r : Mor X (hl.wire w)) (g : Profile L.K) :
    L.unary.pred (bip (X ⊗ₒ k.E) (hl.wire w ⊗ₒ k.E)) :=
  relay L.unary.toRawPP (r ⊗ₐ k.α) (hl.wire w ◁ₐ k.β)
    (L.unary.ten.lcyl _ k.P) (L.unary.ten.lcyl _ k.Q) (hl.backside w g k.K)

/-- Shift on tight slots. -/
def shift (q : Nat.Primes) (f g : Profile L.K) :
    L.unary.pred (bip (hl.tight f ⊗ₒ k.E) (hl.tight g ⊗ₒ k.E)) :=
  k.relation g.tightWidth (hl.rad q f.tightWidth g.tightWidth) g

end PriorKit
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape
