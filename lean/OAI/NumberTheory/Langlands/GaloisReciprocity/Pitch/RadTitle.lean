module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.RawAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Title
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Hall
import OAI.NumberTheory.Langlands.GaloisReciprocity.Curtain
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Extend
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Marginal

/-!
# Title movement for all radices

A weak form (inequality only) works even when moving radially at the
window prime or a non-retained prime. Only needs the radix to be used.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open ArithmeticIntersections

variable {R : Arith} {g : Geo} {k : Seat R g.K}
    {p q : Nat.Primes} {v w : ℝ} {F : Profile g.K.G}

lemma paneMove (h : k.Hall p w F) (hq : q ∈ k.t.uses)
    (hv : F.mass ≤ v) (hw : v ≤ w) (C : R.Bundle) (a b)
    {M} (hm : k.Orbital p M) :
    k.radWin C q v w p a b (k.pane C w p a b F M) ≤ k.pane C v p a b F M := by
  refine (k.P.place p).le_of_ele fun e =>
    ((k.ferry_radWin ..).ele (h.pane_spec C a b hm e).1).trans
      ((e.ele_of_le ?_).trans ((h.openAt hv).pane_spec C a b hm e).2)
  unfold Seat.aper
  exact (h.stop.rad_sp ..).trans (by rw [h.rad_slot C hq (h.openAt hv).nonneg hw])

lemma programMove (h : k.Hall p w F) (hq : q ∈ k.t.uses)
    (hv : F.mass ≤ v) (hw : v ≤ w) (hp : g.K.good p) (span : g.C.FiniteSpan)
    (C : R.Bundle) (a b d z) :
    k.radWin C q v w p a b (program g k C w p a b d F z) ≤ program g k C v p a b d F z := by
  have f := k.ferry_radWin C q v w p a b
  unfold program
  split
  · intro _
    apply f.gc.galois.le_iff_le.mpr
    refine Finset.sup_le fun τ hτ => f.gc.galois.le_iff_le.mp ?_
    refine le_trans ?_ (Finset.le_sup hτ)
    refine le_inf ?_ ((f.mono inf_le_right).trans (paneMove h hq hv hw C a b
      (curtain_orbital h.toValid hp span τ)))
    exact (f.mono inf_le_left).trans ((h.stop.rad_sp ..).trans
      (h.stop.sp_mono _ _ _ _ (k.rad_st_le ..)))
  · rw [f.bot]

public theorem titleMove (law : k.Laws) (panes : k.PaneLaw)
    (hq : q ∈ k.t.uses) (hv : F.mass ≤ v) (hw : v ≤ w)
    (hp : g.K.good p) (span : g.C.FiniteSpan)
    (M : MountOp g.S R) (a b d) {A} (x : Ray g → g.S.Cut A) :
    k.radWin (M.r.tile A) q v w p a b (title g k M w p a b d F x) ≤
      title g k M v p a b d F x :=
  programMove ⟨law,panes,law.retained hp,hv.trans hw⟩ hq hv hw hp span ..


end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
