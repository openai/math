module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.BinaryDefs
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.IsProfile.Profile

/-!
# Graph gates

The outputs required from the gate construction
(`fc:gates:construction` and `fc:gates:splitting`), on wires.
That our gates are indeed of the indicated form (from tapes)
will be encoded in the denominator predicate itself.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms

open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}
  (D : W.Denoms)

/-- Gate on a wire `X`, factoring through `Y`. -/
structure Gate (F U : Pattern G.Z) where
  X : W.C
  pos : 0 < W.size X
  Y : W.C
  i : Mor X Y
  p : Mor Y X
  i_strict : W.score.Strict i
  p_strict : W.score.Strict p
  has : D.Has U (fun x y => W.score.tr y i ≫ₐ W.score.tr x p)
  tests : G.Tests W.score.nu F (fun x y => W.score.tr y i ≫ₐ W.score.tr x p)

/-- Gate with splitting. The split uses two independent strict
arrows summing to 1 on the middle wire, for applications to `a`
and `b` respectively. -/
structure Split (F U a b : Pattern G.Z) extends Gate D F U where
  left : Mor Y Y
  right : Mor Y Y
  add : left + right = aid Y
  left_strict : W.score.Strict left
  right_strict : W.score.Strict right
  left_soft : G.Soft W.score.nu a (fun x y => W.score.tr y left ≫ₐ W.score.tr x p)
  right_soft : G.Soft W.score.nu b (fun x y => W.score.tr y i ≫ₐ W.score.tr x right)

/-- Existence of gates. -/
class Workshop : Prop where
  gate {F U : Pattern G.Z} :
    F.IsProfile → F.Margin U → U.IsProfile → U ≠ 0 → Nonempty (Gate D F U)
  split {F U a b c : Pattern G.Z} :
    a.Triangle b c → a ≠ 0 → b ≠ 0 → c.Margin F →
    F.IsProfile → F.Margin U → U.IsProfile → Nonempty (Split D F U a b)

variable {D} {F U : Pattern G.Z}

/-- The gate itself, as operator. -/
abbrev Gate.op (g : D.Gate F U) : G.Z → G.Z → Mor g.X g.X :=
  fun x y => W.score.tr y g.i ≫ₐ W.score.tr x g.p

end OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms
