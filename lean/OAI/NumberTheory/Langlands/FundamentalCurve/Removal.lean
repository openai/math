module

public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagLength
public import OAI.NumberTheory.Langlands.WindowTight
public import OAI.NumberTheory.Langlands.Profile.Pull

/-!
# AJ:prior (supplement to the window targets)

Certificate of the near-isomorphism, in lifted coordinates (as in AJ:limits).
Two axes, `false` horizontal, `true` active.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections
open scoped Ac

namespace Tower.Atlas

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  (A : T.Atlas) [A.Valid] (L : T.Level)

def mixed (w : NNReal) (a b : Profile L.K) {X} (x : (T.prod Bool).pred X) :
    L.unary.pred (X ⊗ₒ A.tapeWire w) :=
  Classical.epsilon fun g =>
    T.enter false (L.D.sub.incl g) =
      (A.arc true false).gCut w (a.pull L.proj) (b.pull L.proj) x

/-- A second specialization of the grades. -/
structure Sample (L : T.Level) extends RankPP B.R.N where
  ten : TensorPP toRawPP
  sp : ∀ {X}, L.unary.pred X → toRankPP.pred X
  d : ℝ

variable {L}

def Sample.before (L : T.Level) : Sample L :=
  ⟨L.unary.toRankPP, L.unary.ten, id, 1⟩

def Sample.residue (χ : L.CompactPt) : Sample L :=
  ⟨L.unary.toRankPP, L.unary.ten, χ.residue, 1⟩

@[implicit_reducible]
def Sample.window [RankQuotients.{0}] (L : T.Level) (v : Option Nat.Primes)
    (e : (B.compact v).Eval) (d : ℝ) : Sample L :=
  let p := L.evalRead v e d
  ⟨p.toRankPP, p.ten, p.sp, d⟩

def Sample.At [RankQuotients.{0}] (χ : L.CompactPt) (s : Sample L) : Prop :=
  have : Nonempty L.CompactPt := ⟨χ⟩
  s = .before L ∨ s = .residue χ ∨
    ∃ v e d, L.compactPt v e = χ ∧ 0 ≤ d ∧ s = .window L v e d

def Sample.left (s : Sample L) (X) {W} (r : s.pred (bip W W)) :
    s.pred (bip (X ⊗ₒ W) (X ⊗ₒ W)) :=
  s.map (bip.lift (X ◁ₐ bip.fst) (X ◁ₐ bip.snd)) (s.ten.lcyl X r)

def withWire (s : Sample L) (w) (E) (a b : Profile L.K) {X} (x : (T.prod Bool).pred X) :
    s.pred (X ⊗ₒ (A.tapeWire w ⊗ₒ E)) :=
  s.map (tAssoc _ _ _).hom (s.ten.cyl E (s.sp (A.mixed L w a b x)))

/-- A cospan: arrow and identity carry the two cuts into a common target
cut; cokernel errors ≤ tol; rank discrepancies given (uniformly, thus
canceling upon taking intervals). -/
structure Sample.Triangle (s : Sample L) {X} (r : s.pred (bip X X))
    (p q t : s.pred X) (tol drop add : ℝ) : Prop where
  left : s.image r p ≤ t
  right : q ≤ t
  err : rk t - rk (s.image r p) ≤ tol
  err' : rk t - rk q ≤ tol
  ranks : rk p = rk t + drop
  ranks' : rk t = rk q + add

/-- Simultaneous near-isomorphism diagram. One arrow for all grades,
so exact compatibility with restrictions. -/
structure Charts (s : Sample L) (w : NNReal) (E : B.R.N)
    (r : L.unary.pred (bip (A.tapeWire w ⊗ₒ E) (A.tapeWire w ⊗ₒ E)))
    (H F G : Profile L.K) (ε : ℝ) : Prop where
  arrow : IsArrow s.toRawPP (s.sp r)
  arrow_left (X) : IsArrow s.toRawPP (s.left X (s.sp r))
  near {a b} (hab : a ≤ b) (hb : b ≤ G)
      {X} {x : (T.prod Bool).pred X} (hx : (T.stages fun _ => L).mem x) :
    let c := s.d * L.unary.mass X * L.unary.mass E
    s.Triangle (s.left X (s.sp r))
      (A.withWire s w E a b x)
      (A.withWire s w E (H+a) (H+b) x)
      (A.withWire s w E (F+a) (F+b) x)
      (c * ε) (c * (A.tape.mult * F.mass)) (c * (A.tape.mult * (H.mass - F.mass)))

variable (L)

/-- Removal of the prior, diagonally and at χ. -/
structure Removal [RankQuotients.{0}] : Prop where
  horizontal : ∃ f : L.unary.Emb (T.prod Bool),
    (∀ {X} (x : L.unary.pred X), T.enter false (L.D.sub.incl x) = f x) ∧
    ∀ {X} (y : (T.prod Bool).pred X), f.range.mem y ↔
      (T.const true).mem y ∧ (T.stages fun _ => L).mem y
  points (p : Nat.Primes) : ∃ χ : L.CompactPt, χ.label = some p
  enter {w : NNReal} {a b : Profile L.K} (hab : a ≤ b) (hb : b.mass ≤ w)
      {X} {x : (T.prod Bool).pred X} (hx : (T.stages fun _ => L).mem x) :
    T.enter false (L.D.sub.incl (A.mixed L w a b x)) =
      (A.arc true false).gCut w (a.pull L.proj) (b.pull L.proj) x
  remove {χ : L.CompactPt} {p} (hp : χ.label = some p)
      {w : NNReal} {H G : Profile L.K} (hw : (H+G).mass ≤ w)
      {ε} (hε : 0 < ε) :
    ∃ F ≤ H, ∃ E, 0 < L.unary.mass E ∧ ∃ r, ∀ s : Sample L, s.At χ →
      A.Charts s w E r H F G ε
  width {χ : L.CompactPt} {p} (hp : χ.label = some p) {s : Sample L} (hs : s.At χ)
      {q} (hq : q ≠ p)
      {w u : NNReal} (hu : w ≤ u) {a b : Profile L.K} (hab : a ≤ b) (hb : b.mass ≤ w)
      {X} {x : (T.prod Bool).pred X} (hx : (T.stages fun _ => L).mem x) :
    s.map (X ◁ₐ A.rad q w.property u.property) (s.sp (A.mixed L w a b x)) ⊔
      s.sp (A.mixed L u a b ⊥) =
    s.sp (A.mixed L u a b x)
  -- also need lower maps to lower; subsumed by x = bottom above.
  rectangle {χ : L.CompactPt} {s : Sample L} (hs : s.At χ)
      {X} (x : L.unary.pred X) {W} {a b : L.unary.pred W} (hab : a ≤ b) :
    s.sp ((L.unary.ten.cyl W x ⊓ L.unary.ten.lcyl X b) ⊔ L.unary.ten.lcyl X a) =
      (s.ten.cyl W (s.sp x) ⊓ s.ten.lcyl X (s.sp b)) ⊔ s.ten.lcyl X (s.sp a)

end Tower.Atlas

class HaveRemoval : Prop extends HaveCompactRead where
  removal {B : Base} [B.Valid] [B.R.NeutralTensor]
    {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    (A : T.Atlas) [A.Valid] (L : T.Level) : A.Removal L

end OAI.NumberTheory.Langlands.FundamentalCurve
