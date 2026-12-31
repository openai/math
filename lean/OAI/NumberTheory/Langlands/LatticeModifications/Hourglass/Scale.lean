module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Brace

/-!
# One-cell test
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass

open Supply Vacuum Dust Easel Filter

variable {N : Ac.{0}} [Tensor N]

structure Reading (S : Scheme) (T : Tray)
    (w : Weave N Badge) (r : RateCard) (c : Cost N)
    (vol : (Col → ℝ) → ℝ) (e : ℝ) (A : Tokens) (z : Cell Badge) (x : Badge) : Prop where
  unit : r.unit z.A = r.rate x
  in_tray : x ∈ T.badges
  col : x.col = S.col
  up : UpTo (ceiling S T) z.A
  rank : Sized w r c vol (3*e) z x A
  loss : c.loss (w.retain z) ≤ 6*e*r.rate x

class Balance : Prop where
  read {N : Ac.{0}} [Tensor N] {w : Weave N Badge}
      {S d T R r c vol e v A z x} :
    0 < e → Store S d T R w r c vol e v → Piece S d T R A z x →
    Reading S T w r c vol e A z x

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass
