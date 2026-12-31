module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Move.MoveEmb
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Witness
public import OAI.NumberTheory.Langlands.KeepsOpt
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ActiveValid

/-!
# Expression degrees against product predicates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {I J : Type} [Finite I] [Finite J] {x : I} {y : J}
  {e : T.Active x} (d : e.Diagonal)
  {r : T.Active y} (c : r.Diagonal) (m : Move T x y)
  {ι : Type} (l : ι → Pattern T x) {X : B.R.N}

def express (E : LineExpr ι X) : Form (e.F.bundle X).gen :=
  E.eval e.F.toAF (witnessLine d ∘ l)

def Spectral (E : LineExpr ι X) :=
  (express d l E).rep.KeepsOpt (Set.range e.cut)

def Refracts : Prop :=
  ∀ {ι : Type} (l : ι → Pattern T x) {X : B.R.N} (E : LineExpr ι X)
    (p : (T.prod I).pred X),
    (express c (m.pat ∘ l) E).d (r.cut (m.emb p)) =
      (m.factor : EReal) * (express d l E).d (e.cut p)

class Spectrum (T : Tower B) : Prop where
  spectral {I : Type} [Finite I] {x : I} {e : T.Active x}
    [e.Valid] (d : e.Diagonal) [d.Good]
    {ι : Type} (l : ι → Pattern T x) {X : B.R.N} (E : LineExpr ι X) :
    Spectral d l E
  refracts {I J : Type} [Finite I] [Finite J] {x : I} {y : J}
    {e : T.Active x} [e.Valid] (d : e.Diagonal) [d.Good]
    {r : T.Active y} [r.Valid] (c : r.Diagonal) [c.Good]
    (m : Move T x y) : Refracts d c m

export Spectrum (spectral refracts)
end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
