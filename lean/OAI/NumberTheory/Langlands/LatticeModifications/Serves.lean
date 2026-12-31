module

public import OAI.NumberTheory.Langlands.LatticeModifications.FeedSale
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill.FeedAbacus
import OAI.NumberTheory.Langlands.LatticeModifications.Pile

/-! # Beams feeding via coefficient extensions -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Lab DG Probe _root_.CategoryTheory
open scoped Ac

variable {ι κ σ : Type} [Fintype σ] {d : σ → ℕ} {L : Lab ι} {K : Lab κ}
    {s : Stencil σ ι} {t : Stencil σ κ} {H : Heart} {G : Graph}
    {a r x y : ℝ}

namespace Lab.Venue

/-- Variant of feeding a roll: may extend the metal for the witness. -/
structure Serves (V : Venue L) (g : G.Rep V.C.Obj) (s : Stencil σ ι)
    (R : Roll G (Line ℚ d) H.C) (r : ℝ) : Prop where
  pos : 0 < r
  serves {Y : Mint H} {a} (y : Y.Good a) :
    ∃ (N : Metal) (F : Y.metal.C ⟶ N.C), N.Good ∧ F.Shows Y.metal.price N.price 1 ∧
      ∃ j : Light V.C N d, Light.Softly V j s (r*a) ∧
        Light.Draws j (R.post (Y.up ⋙ F.h)) g

namespace Serves

variable {V : Venue L} {g : G.Rep V.C.Obj} {R : Roll G (Line ℚ d) H.C}

theorem master [ComparisonAPI] {Y : Mint H} (e : Y.Master)
    (p : 0 < r) {j} (h : Light.Softly V j s r) (u : Light.Draws j (R.post Y.up) g) :
    V.Serves g s R r := by
  refine ⟨p,fun y => ?_⟩
  obtain ⟨_,n,F,_,f,k,⟨w⟩⟩ := e.common y
  exact ⟨_,_,n,k,_,h.post e.metal f,⟨(Light.draws_post u F).some.restrict (R.matchPost w)⟩⟩

variable (h : V.Serves g s R r)
include h

theorem post {J : Heart} {F : AF H.C J.C} (f : F.Scales a) (a0 : 0 < a) :
    V.Serves (H := J) g s (R.post F.inRoll) (r * a) := by
  refine ⟨mul_pos h.pos a0,fun y => ?_⟩
  rw [mul_assoc]
  exact h.serves (y.pull f a0)

theorem restrict {R'} (e : R.Match R') : V.Serves g s R' r := by
  refine ⟨h.pos,fun y => ?_⟩
  obtain ⟨_,_,n,k,_,w,u⟩ := h.serves y
  exact ⟨_,_,n,k,_,w,⟨u.some.restrict (e.post _)⟩⟩

theorem pre {G' : Graph} (f : Graph.Map G' G) :
    V.Serves (g.pre f) s (R.pre f) r := by
  refine ⟨h.pos,fun y => ?_⟩
  obtain ⟨_,_,n,k,_,w,u⟩ := h.serves y
  exact ⟨_,_,n,k,_,w,Light.draws_pre u f⟩

end Serves

theorem Feeds.serves [MintLaw] [ComparisonAPI]
    {V : Venue L} {g : G.Rep V.C.Obj} {R : Roll G (Line ℚ d) H.C}
    (h : V.Feeds g s R r) : V.Serves g s R r := by
  obtain ⟨_,w,u⟩ := h.feeds_one H.master.toGood
  exact Serves.master H.master h.pos w u

end Lab.Venue

variable [CanvasLaw] {b : ℕ}

theorem Scene.Ready.sold_serves [PackLaw] {A : Scene L} {m : Seal.Mode} (h : A.Ready)
    (ab : (A.sec m).P.Bench b) (c : s.Covers L)
    {R : Roll A.seed (Line ℚ d) H.C} (k : R.High)
    (f : (A.sec m).Feeds (A.gen m) s R x)
    {V : Venue K} {g : A.seed.Rep V.C.Obj} {p : Route ι κ} (v : V.License L p)
    (u : ∀ w, t.route w = p (s.route w))
    (e : V.Serves g t R y) :
    A.SoldAt m V p g (x/y) := by
  have i := H.master.toGood
  obtain ⟨N,_,n,w,_,t,d⟩ := e.serves i
  have b := (f.beam ab i).post (N := N) i.metal w
  rw [mul_one] at b t
  exact h.sold_softly c v u n (positive_post (k.positive _) w) b e.pos t d

variable [Test.RFLaw]

theorem Studio.Correct.serves {U : Studio ι} (h : U.Correct b)
    {Y : Mint U.heart} (e : Y.Master) {f} (P : U.test.Pencil d s) :
    (U.test.venue Y.metal.price f).Serves (U.shadow Y) s (U.film P) 1 :=
  .master e one_pos (P.softly _ h.rich) (P.draws _ (h.shadow e.toGood))


namespace PIT.Playbill

-- Projection-based composite equalities
set_option backward.isDefEq.lazyProjDelta false

variable [CastLaw] {I D : Type} [AddCommGroup D] {M : Machine I}
    {B : Playbill M D ι} {Y : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Mint B.reader.heart} {f : B.test.Feasible Y.metal.C}

theorem Stocked.serves (h : B.Stocked b) (e : Y.Master) {t : Ruler M D (Line ℚ d)}
    (k : t.Calibrated B.edict s) :
    (B.test.venue Y.metal.price f).Serves (H := B.reader.heart) (B.studio.shadow Y)
      s ((Abacus.mk B.stamp t).roll B) 1 :=
  (h.correct.serves e k.pencil).restrict (h.cast.abacus k.toRuns)

theorem Polished.serves (h : B.Polished L b) (e : Y.Master) {g : G.Map B.seeds}
    {a : Abacus M D (Line ℚ d)} (k : a.Valid B s r g) :
    (B.test.venue Y.metal.price f).Serves (H := B.reader.heart) ((B.studio.shadow Y).pre g)
      s ((a.roll B).pre g) r := by
  obtain ⟨F,p,⟨q⟩⟩ := h.switch k.calibrated.toRuns k.toPlaced
  exact one_mul r ▸
    (((h.toStocked.serves e k.calibrated).pre g).post p k.pos).restrict q

end PIT.Playbill

end OAI.NumberTheory.Langlands.LatticeModifications
