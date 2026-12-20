/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Endgame.Echo

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Eng.Tableau.Study

open Growth NSA Tally HX HX.Obj Square Square.Curve Setup Meter
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums Sweep.SumPlus

variable {z : Station} {k : Setup z} {I : Type} [Fintype I]
variable [Soundness] [Tight]
variable {t : Tableau k I}

variable (s : t.Study)


def winter := t.ridge.winter s.u s.draw

def vert (i) := (s.u.vertical (main i) (s.draw (main i))).val
def hor (i) := (s.u.horizontal (main i) (s.draw (main i))).val

theorem stripe (i i') :
    s.u.twine s.draw (t.ridge.hi i) (t.ridge.hi i') =
    t.vw i * t.hw i' *
      (t.r i*t.r i' + s.vert i*t.r i' + t.r i*s.hor i') := by
  rw [← rate_hh]; rfl

theorem stripe_bound (i i') :
    s.u.twine s.draw (t.ridge.hi i) (t.ridge.hi i')
      ≤ₐ[t.m.v] 3 * (t.vw i * t.d i) * (t.hw i' * t.d i') := by
  have a : |s.vert i| ≤ₐ[t.m.v] t.r i := by
    unfold vert
    xrtrop only [s.u.vert_bound (main i) (s.draw (main i)),
      t.game.r_ok (main i),t.radius_eq i]
  have b : |s.hor i'| ≤ₐ[t.m.v] t.r i' := by
    unfold hor
    xrtrop only [s.u.hor_bound (main i') (s.draw (main i')),
      t.game.r_ok (main i'),t.radius_eq i']
  have e : (t.r i*t.r i' + s.vert i*t.r i' + t.r i*s.hor i')
      ≤ₐ[t.m.v] 3 * (t.d i * t.d i') := by xtrop +cash
  rw [s.stripe]
  xtrop +cash only [e,t.vw i*t.hw i'*(3 * (t.d i*t.d i'))]

theorem winter_bound : s.winter ≤ₐ[t.m.v] 3*t.V*t.H := by
  unfold winter Sweep.Ridge.winter V H
  rw [Finset.mul_sum _ _ 3, Finset.sum_mul]
  focus_sum; intro i; focus_sum; exact s.stripe_bound i

omit [Soundness] [Tight] in
private theorem tiny_swing {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj} {r ε : ℝˢ}
    (a : Span G (-r) r) {Y P T L : V.Flag}
    (n : Y.Nudged L r)
    (e : L.ntr.val - Y.ntr.val ≺ ε)
    (p : (P.nd Y).val ≺ ε)
    (q : (T.nd L).val ≺ ε) :
    (a.swing T P).val ≺ ε := by
  have d := a.clamp_move T P L Y
  rw [a.clamp_of n] at d
  have lip (X Z : V.Flag) : |X.ntr - Z.ntr| ≤ X.nd Z :=
    (X.abs_ntr_sub_le_nd₁ Z).trans (X.nd₁_le_nd Z)
  unfold Span.swing
  xrtrop only [e,p,q,d,lip (a.clamp T P) Y,lip T L]

namespace Sharp
variable {s} {δ} {L} (w : s.Sharp δ L)
include w

theorem tiny_vert (i) : s.vert i ≺ t.ε :=
  tiny_swing (t.game.circle (main i)) (w.step i).symm (w.ideal.mean i)
    (show ((s.P i).nd (t.y i)).val ≺ t.ε by xtrop only [s.P_near i]) (w.near i)

theorem tiny_hor (i) : s.hor i ≺ t.ε := by
  have p : t.hd i (s.P i) (t.y i) ≺ t.ε := by
    xtrop only [hd_le t i (s.P i) (t.y i),s.P_near i]
  have q : t.hd i (s.T i) (L i) ≺ t.ε := by
    xtrop only [hd_le t i (s.T i) (L i), w.near i]
  exact tiny_swing (t.game.circle (main i))
    ((w.step i).symm.map (z.weaver (t.s i))) (w.ideal.meanH i) p q

theorem winter_eq : s.winter ≐[t.ε ^ 2] t.V*t.H := by
  unfold winter Sweep.Ridge.winter V H
  rw [Finset.sum_mul]
  focus_sum; intro i; focus_sum; intro j
  rw [s.stripe]
  have e : (t.r i*t.r j + s.vert i*t.r j + t.r i*s.hor j) ≐[t.ε ^ 2] t.d i*t.d j := by
    xtrop +cash only [w.tiny_vert i,w.tiny_hor j]
  rw [show t.vw i*t.d i*(t.hw j*t.d j) = t.vw i*t.hw j*(t.d i*t.d j) by ring]
  xtrop +cash only [e]

end Sharp

end OAI.NumberTheory.RankCircuits.SQ.Eng.Tableau.Study
