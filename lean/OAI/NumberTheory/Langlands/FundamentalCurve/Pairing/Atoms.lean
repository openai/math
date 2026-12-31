module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Model.Coin

/-!
# A dyadic tree of projectors
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
open Shadow

variable {G : Ground} {k W : Type} [Field k] {P : Pool W}
  {A : Arena G} (d : Model k P) (s : Scores A d.R)

/-- Physical readings of dyadic interval projector events.
Label the depth n atoms left-to-right from 0. -/
structure Atoms (i : P.I) (a : ℕ → ℕ → d.R) : Prop where
  root : a 0 0 = 1
  split (n j) : a n j = a (n+1) (2*j) + a (n+1) (2*j+1)
  mul (n j k) : a n j * a n k = if j = k then a n j else 0
  mem (n j) : a n j ∈ d.onWord {i}
  clear (n j) : s.Clear (a n j)
  rank (n j) : s.rank (a n j) ≤ (1/2)^n

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
