module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Model
public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.Laws

/-! # Playfield laws -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Scores

open Shadow

variable {G : Ground} {A : Arena G}
variable {k : Type} [Field k] {W : Type} {P : Pool W}

/-- Laws on the pool ring of operators. Multiplication is ordinary
composition (right factor acts first). Fields accessible as e.g.
`s.mul.rank_left f g` or `s.inverse h₁ h₂`. -/
class Play (d : Model k P) (s : Scores A d.R) : Prop extends Laws s where
  mul : s.Combo s s (· * ·)
  inverse {x y} : x*y = 1 → y*x = 1 → s.Inverse s x y
  clear_algebraMap (a) : s.Clear (algebraMap k d.R a)
  rank_one : s.rank 1 = 1
  pres_move (p : P.Move) : s.Pres s 1 (d.move p)
  inv_word {x} {I} : x ∈ d.onWord I → s.rank x = 1 →
    ∃ y ∈ d.onWord I, x*y = 1 ∧ y*x = 1
  tan_word {p x I} : s.StrictAt p x → x ∈ d.onWord I → s.tan p x ∈ d.onWord I
  tr_word (z) {x I} : s.rat x → x ∈ d.onWord I → s.tr z x ∈ d.onWord I
  tensorPair {x y I J} : x ∈ d.onWord I → y ∈ d.onWord J → Disjoint I J →
    s.TensorPair s s x y (x * y)

export Play (mul inverse clear_algebraMap rank_one pres_move inv_word tan_word tr_word tensorPair)
