/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Meter.Strip

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Meter

open Growth NSA Tally HX HX.Obj
open scoped Classical

set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}

namespace Span

variable {a b} (s : Span G a b)
variable {X Y : V.Flag}

theorem trace (h : X.Within a b) :
    s.area (fun t => (X.cut t).dim) = X.tr - G.res a * V.dim := by
  rw [Flag.tr,h.lift s.le _ s.lo s.hi]
  simp only [Sub.dim_top,Sub.dim_bot,mul_zero,sub_zero,add_sub_cancel_left]
  rfl

theorem over (h : X.Within a b) (k : Y.Within a b) :
    s.area (fun t => (X.cut t).leak (Y.cut t)) = X.over Y := by
  rw [Flag.over,h.cross k s.le _ s.lo s.hi]
  simp; rfl

theorem float (h : X.Within a b) (r) (m : G.Mod r)
    (k : (Y.shift r m).Within a b) :
    s.area (fun t => (X.cut t).leak (Y.cut (t-r))) = X.owe Y (-G.res r) := by
  have e := s.over h k
  rw [← Flag.owe_zero,Flag.owe,Flag.finePt_shift,Arena.Pt.owe_shift_right,zero_sub] at e
  simpa only [Flag.cut_shift] using e

theorem float_unit (h : X.Within a b) (r) (m : G.Mod r)
    (k : (Y.shift r m).Within a b) :
    s.area (fun t => (X.cut t).leak (Y.cut (t-r)) / V.volumeUnit) =
      X.nowe Y (-G.res r) := by
  rw [Flag.nowe_eq,← s.float h _ _ k]
  focus_sum; intro; rfl

end Span

/-- Huber penalty with clipping radius `r`, normalized. -/
def huber (X Y : V.Flag) (r : G.R) :=
  (X.nd Y ^ 2 - X.ntail Y (-r)^2 - Y.ntail X (-r)^2) / 2

@[legal] theorem legal_huber : Legal (@huber G _ C) := by unfold huber; legal

theorem tail_add (X Y : V.Flag) (r : G.R) :
    X.ntail Y r ^ 2 + Y.ntail X (-r)^2 =
      X.nd Y ^ 2 + 2*r*(X.ntr-Y.ntr) + r^2 * V.unitView.mass := by
  unfold Flag.ntail Flag.nd Flag.ntr
  rw [Arena.Pt.tail_sum]
  flat X.unitPt Y.unitPt; ring

theorem huber_eq {X Y : V.Flag} {a b r}
    (h : X.box a) (k : Y.box b) (ma : G.Mod a) (mb : G.Mod b)
    (le : G.res a + G.res b ≤ r) :
    huber X Y r = X.nd Y ^ 2 / 2 := by
  rw [huber,Flag.ntail,Flag.ntail,
    (h.unitPt ma).tail_zero (k.unitPt mb) (by cash),
    (k.unitPt mb).tail_zero (h.unitPt ma) (by cash)]
  ring

theorem Span.huber_strip {a} (s : Span G (-a) a) (X Y : V.Flag) :
    s.area (fun t => X.nowe Y (-s.clock t)) =
      huber X Y (G.res a) + G.res a*(X.ntr - Y.ntr) + G.res a^2*V.unitView.mass/2 := by
  have e := s.strip_unit X Y 0
  simp only [zero_sub,G.res_neg,neg_neg] at e
  rw [e,huber]
  linear_combination (tail_add X Y (G.res a))/2

end OAI.NumberTheory.RankCircuits.SQ.Meter
