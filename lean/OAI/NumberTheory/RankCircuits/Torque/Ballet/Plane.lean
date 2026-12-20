/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Ballet.Line
public import OAI.NumberTheory.RankCircuits.Torque.Velocity.Flow
public import OAI.NumberTheory.RankCircuits.Torque.Velocity.Marginal

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ballet
open NSA ScaleSeq Growth HX Square Assembly Pas Sticky St
open Prism (lane)
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {w : Curve C H t}
  {V : C.Obj} {V' : HPrime → H.Obj} {a : w.Bundle V V'}
variable {d : Recipe} {q : Strip} {ε : ℝˢ}
variable {p : Play d q ε V} {z : G.R} {m K : ℝ}


open Velo Arena

namespace Fit
variable (hp : Fit p z K)

def focus : Focus V.unitView := ⟨p.y.base.unitPt, hp.wide.mass⟩

/-- Base sends (δt, _) to Y(t), so velocity variable v = first phase coordinate. -/
def baseLine (x : Phase) :=
  hp.focus.proj _ (hp.ui_line (x.1/q.δ d))

lemma base_seen (x : Phase) :
    (hp.baseLine x).Seen (p.Y (std (x.1/q.δ d))).unitPt := hp.focus.seen_proj _

lemma base_D : ∃ A, 0 ≤ A ∧ A ≤ K ∧
    ∀ x y, D (hp.baseLine x) (hp.baseLine y) = (A * (x.1-y.1)) ^ 2 := by
  obtain ⟨A,a,b,h⟩ := hp.line_st
  refine ⟨A,a,b,fun x y => ?_⟩
  rw [((hp.base_seen x).D (hp.base_seen y)).unique
    ((h (HasSt.of_std _) (HasSt.of_std _)).pow 2)]
  rw [mul_pow,sq_abs,← mul_pow]
  congr 1
  field_simp [ne_of_gt (q.δ_pos d)]


lemma see_zero : (0 : hp.focus.Tang).Seen p.y.base.unitPt := Focus.Tang.seen_zero _

lemma base_zero : hp.baseLine 0 = 0 := by
  have h := hp.base_seen 0
  simp [hp.Y_zero] at h
  exact h.unique hp.see_zero


def plane : Plane hp.focus.Tang where
  base := hp.baseLine
  flat := by
    obtain ⟨A,-,-,h⟩ := hp.base_D
    exact {
      base := hp.base_zero
      move := by intros; simp [h]
      speed := by intro x r; rw [← hp.base_zero,h,h]; simp; ring
    }

include hp in
lemma ramp_ui : p.P.unitPt.UI 0 := hp.jog_P.zero_ui

lemma active : hp.plane.Active (hp.focus.beta p.P.unitPt) := by
  have n := hp.focus.norm_bdd hp.ramp_ui
  have tiny (u : ℝ) : p.P.unitPt.pair (p.Y (std u)).unitPt ≺ 1 :=
    hp.turn_neutral p.live_y (by trop)
  have zero : p.P.unitPt.pair hp.focus.center ≺ 1 := by simpa [focus,hp.Y_zero] using tiny 0
  have e (x : Phase) : hp.focus.beta p.P.unitPt (hp.plane.base x) = 0 := by
    refine ((hp.base_seen x).beta n).unique ?_
    rw [Pt.pair_comm,hp.focus.center.pair_comm,HasSt,EmbedStd.zero]
    trop only [tiny (x.1/q.δ d),zero]
  exact Focus.active_axes n (by simp [e]) (by simp [e])

/-- Draw a lane label; value includes δ. -/
structure Draw (f : Velo.Label) (X : V.unitView.Pt) : Prop where
  pl : PL f
  seen : (hp.plane.render f).Seen X

def ramped (a : ℝ) (f : Velo.Label) :=
  hp.focus.flow p.P.unitPt hp.ramp_ui (q.δ d * a) (hp.plane.render f)


/-- Read a lane label after ramp. -/
structure Read (a : ℝ) (f : Velo.Label) (X : V.unitView.Pt) : Prop where
  nn : 0 ≤ a
  pl : PL f
  seen : (hp.ramped a f).Seen X

lemma draw_zero : hp.Draw (fun _ => 0) p.y.base.unitPt :=
  ⟨PL.const _, by rw [Plane.render_zero]; exact hp.see_zero⟩

lemma draw_line {u u₀} (h : HasSt u u₀) :
    hp.Draw (fun x => q.δ d * u₀ * x.1) (p.Y u).unitPt := by
  refine ⟨PL.first.scale _, ?_⟩
  have e := hp.plane.render_dir (q.δ d * u₀) 0
  simp only [zero_mul,add_zero] at e
  rw [e]
  have s := hp.base_seen (q.δ d * u₀, 0)
  simp only [mul_div_cancel_left₀ _ (q.δ_pos d).ne'] at s
  exact s.of_tiny (hp.line_tiny h)

namespace Draw
variable {hp} {X Y : V.unitView.Pt} {f g : Velo.Label}

lemma congr (x : hp.Draw f X) (e : ∀ v, f v = g v) :
    hp.Draw g X := funext e ▸ x

lemma read (x : hp.Draw f X) {a : ℝ} (ha : 0 ≤ a) :
    hp.Read a f (X + G.ofReal (q.δ d * a) • p.P.unitPt) :=
  ⟨ha,x.pl,x.seen.flow hp.ramp_ui _⟩


lemma shift (x : hp.Draw f X) {c c₀} (st : HasSt c c₀) :
    hp.Draw (fun v => f v + c₀) (X.shift c) := by
  refine ⟨x.pl.add (PL.const _), ?_⟩
  rw [Plane.render_shift _ x.pl]
  apply (x.seen.shift c₀).of_tiny
  have h : (X.shift c).d (X.shift (G.ofReal c₀)) ^ 2 =
      (c - G.ofReal c₀)^2 * V.unitView.mass := by flat X; ring
  rw [hp.wide.mass] at h
  trop only [h,st]

lemma inf (x : hp.Draw f X) (y : hp.Draw g Y) :
    hp.Draw (fun v => min (f v) (g v)) (X⊓Y) :=
  ⟨x.pl.inf y.pl, by rw [Plane.render_inf _ x.pl y.pl]; exact x.seen.inf y.seen⟩

lemma sup (x : hp.Draw f X) (y : hp.Draw g Y) :
    hp.Draw (fun v => max (f v) (g v)) (X⊔Y) :=
  ⟨x.pl.sup y.pl, by rw [Plane.render_sup _ x.pl y.pl]; exact x.seen.sup y.seen⟩


lemma seg (x : hp.Draw f X) (y : hp.Draw g Y) {t} (ht : UnitSeg t) :
    hp.Draw (fun v => (1-t)*f v+t*g v) (X.seg Y (G.ofReal t)) :=
  ⟨(x.pl.scale _).add (y.pl.scale _),
    by rw [Plane.render_seg _ x.pl y.pl ht]; exact x.seen.seg y.seen t⟩

end Draw

namespace Read
variable {hp} {a b : ℝ} {X Y : V.unitView.Pt} {f g : Velo.Label} (x : hp.Read a f X)
include x

lemma at_nn : 0 ≤ q.δ d * a := mul_nonneg (q.δ_pos d).le x.nn

lemma ui : X.UI p.y.base.unitPt := x.seen.ui

lemma congr (e : ∀ v, f v = g v) : hp.Read a g X := funext e ▸ x

lemma inf (y : hp.Read a g Y) :
    hp.Read a (fun v => min (f v) (g v)) (X⊓Y) :=
  ⟨x.nn,x.pl.inf y.pl, by
    rw [ramped, ← Focus.flow_inf _ hp.active x.at_nn x.pl y.pl]
    exact x.seen.inf y.seen⟩

lemma sup (y : hp.Read a g Y) :
    hp.Read a (fun v => max (f v) (g v)) (X⊔Y) :=
  ⟨x.nn,x.pl.sup y.pl, by
    rw [ramped, ← Focus.flow_sup _ hp.active x.at_nn x.pl y.pl]
    exact x.seen.sup y.seen⟩


lemma seg (y : hp.Read a g Y) {t} (ht : UnitSeg t) :
    hp.Read a (fun v => (1-t)*f v+t*g v) (X.seg Y (G.ofReal t)) :=
  ⟨x.nn,(x.pl.scale _).add (y.pl.scale _), by
    have e := Focus.flow_chord hp.ramp_ui hp.active x.at_nn x.at_nn x.pl y.pl ht
    rw [show (1-t)*(q.δ d * a)+ t*(q.δ d * a) = q.δ d * a by ring] at e
    rw [ramped,← e]
    exact x.seen.seg y.seen t⟩

lemma trace (y : hp.Read a g Y) :
    HasSt (X.tr - Y.tr) (tr (hp.plane.render (fun v => f v-g v))) := by
  have h : HasSt (X.tr - Y.tr) (tr (hp.ramped a f) - tr (hp.ramped a g)) := x.seen.diff y.seen
  rw [ramped,ramped,Focus.tr_flow _ x.at_nn,Focus.tr_flow _ x.at_nn,
    add_sub_add_right_eq_sub] at h
  rw [Plane.tr_sub _ x.pl y.pl]
  exact h

lemma distance (y : hp.Read a g Y) :
    HasSt (X.d Y ^ 2) (D (hp.plane.render f) (hp.plane.render g)) := by
  have h := x.seen.D y.seen
  rw [ramped,ramped,Focus.D_flow _ hp.active x.at_nn x.at_nn x.pl y.pl] at h
  simpa using h


lemma order (y : hp.Read b g Y)
    (h : ∀ v, f v + q.δ d * |b-a| ≤ g v) :
    X.tail Y 0 ≺ 1 := by
  have e := hp.plane.mono (x.pl.add (PL.const _)) y.pl h
  rw [Plane.render_shift _ x.pl] at e
  have m : Monotone (hp.focus.flow p.P.unitPt hp.ramp_ui (q.δ d * b)) :=
    (hp.focus.push_ok _).mono
  rw [← x.seen.le y.seen]
  refine le_trans ?_ (m e)
  let l := hp.plane.render f
  apply (l.rep.flow hp.ramp_ui (q.δ d * a)).mono ((l.rep.shift _).flow hp.ramp_ui _)
  have bx : p.P.unitPt.box (G.res (1/2)) := hp.pack.box.unitPt (by trop)
  flat l.out p.P.unitPt using bx

  rw [show q.δ d * |b-a| = |q.δ d*b-q.δ d*a| by rw [← mul_sub, abs_mul, abs_of_pos (q.δ_pos d)],
    cast_abs,cast_sub]
  cash [show G.res (1/2) ≤ 1 by rtrop]

end Read
end Fit
