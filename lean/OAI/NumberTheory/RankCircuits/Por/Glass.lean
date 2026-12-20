/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Por.Wobble

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA St MeasureTheory Velo


open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
set_option synthInstance.maxSize 4096

variable [PlaceAPI]
  {z : Archive} {F : Cab z} {ξ ε : ℝˢ} {r : Grove}

omit [PlaceAPI] in
lemma Bridge.speed_push {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X Y : C.Obj} {P : Board G}
    {a : Body P X} {b : Body P Y} {u : X ⟶ₕ Y} (h : Bridge a b u)
    {k} (s : b.Finite k) :
    HasSt ((h.epi.push (a.run k)).nd (h.epi.push a.base)^2) (b.pace k) := by
  have t : HasSt ((h.epi.push (a.run k)).nd (h.epi.push (a.run P.o)))
      (Real.sqrt (b.pace k)) := by
    apply AlmostEq.trans _ s.st_nd
    unfold Body.base
    have m := (h.epi.push (a.run k)).unitPt.abs_d_sub_pair (b.run k).unitPt
      (h.epi.push (a.run P.o)).unitPt (b.run P.o).unitPt
    trop only [m,h.tiny k,h.tiny P.o]
  simpa only [Real.sq_sqrt s.nn] using! t.pow 2


open Filter
open scoped Topology

namespace Stage.Cruise

variable {S : Stage F ξ ε r} {C : ℝ} (q : S.Cruise C)
  {x : ℝˢ} (l : x ≼ 1) (i : ℤ) {h w : ℝˢ}

include q in
lemma glass (W : Size w ε) (H : Size h ε) {a}
    (ha : r.Tag ε i a) (f : (r.pane w h).Fits z.main a) :
    HasSt (((r.pane w h).φ z.main a (S.wave a x)).nd
        ((r.pane w h).φ z.main a (S.cold a)) ^ 2)
      ((S.rect W H).pace (Token.tap i x l)) := by
  have u := S.bar_shutter W H ha f H _ (f.shutterBar_toBar f.ok.depth.le)
  have p (A) : (r.pane w h).φ z.main a A = u.epi.push ((S.dye a h).map A) := by
    rw [← S.dye_eq]
    exact (f.shutterBar_push f.ok.depth.le _).symm
  rw [p,p,S.dye_wave ha H l,S.dye_base ha H]
  exact u.speed_push (q.rect_fin l i W H)
