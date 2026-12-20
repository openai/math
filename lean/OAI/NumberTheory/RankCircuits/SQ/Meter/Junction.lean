/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Meter.Clamp

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Meter.Span

open Growth NSA Tally HX HX.Obj
open scoped Classical

set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj} {r : ℝˢ}
variable (s : Span G (-r) r) (Y X : V.Flag)

/-- Cost = quadratic on the junction, plus residual one-norm. -/
theorem huber_clamp :
    huber X Y (G.res r) =
      (s.clamp Y X).nd Y ^ 2 / 2 + G.res r * X.nd₁ (s.clamp Y X) := by
  unfold huber clamp upper lower Flag.nd Flag.ntail Flag.nd₁
  simp only [Flag.unitPt_sup,Flag.unitPt_inf,Flag.unitPt_shift,G.res_neg]
  flat X.unitPt Y.unitPt with x y
  rw [show |x - max (min x (y + G.res r)) (y + -G.res r)| =
        max (x-y + -G.res r) 0 + max (y-x + -G.res r) 0 by cash only [s.res_nonneg],
      show max (min x (y + G.res r)) (y + -G.res r) =
        x - max (x-y + -G.res r) 0 + max (y-x + -G.res r) 0 by cash only [s.res_nonneg]]
  cash only [s.res_nonneg]

end OAI.NumberTheory.RankCircuits.SQ.Meter.Span
