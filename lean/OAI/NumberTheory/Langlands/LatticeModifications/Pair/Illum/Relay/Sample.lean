module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Relay
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Playback
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.CipherClip
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Pinned
import OAI.NumberTheory.Langlands.LatticeModifications.Certify

/-! # Playback through final pane -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

open DG _root_.CategoryTheory Probe
variable {I : Type} [Serre.Available.{0}] {f : Starlight} {U : UFrame I}
namespace Relay
variable (r : Relay f U)

abbrev Truss := r.year.GlassTruss (π U) r.fast.n
abbrev trussed (q : r.Truss) := Nonempty (AI (.id _) (q.E.seq r.fold))

lemma truss : ∃ q, r.trussed q :=
  split_truss U (fun _ => U) _

variable [Forge.DialLaw] [DayLaw] [CanvasLaw] [CastLaw] [Test.RFLaw]

abbrev pier := r.fast.start
abbrev stop := r.fast.stop

open Lab

omit [Test.RFLaw] in
lemma stock : r.cat.Stock (r.F.light r.s) :=
  ⟨r.ring.ci,inferInstanceAs (Finite r.F),.of_forall fun _ =>
    ⟨inferInstanceAs (Finite r.F),r.pier.age.choose_spec.prod.valid.bench _,
      (Venue.Passport.refl r.home.venue).safe,one_pos⟩⟩

variable [Db.Law] (a : r.H)

lemma arrayed : Light.Arrayed r.cat (fun _ => r.pier.lamp a) (r.F.window r.F) 1 :=
  fun _ hw hz => Light.Marquee.one (fun _ => a.ready.tails.metal)
    (r.F.cone.tube_subset_ctube hz) hw
    (.of_forall fun _ => (r.pier.age.choose_spec.prod.valid.softly
      _ a.ready.tails.toGood r.pier.tr) (Stencil.soft hw hz))

variable [BareLaw] [Bare.Hand] [EdenLaw] [PackLaw] (b : r.R)

lemma returns (q : r.Truss) (t) : ReturnsTo r.cat.bup (acFunctor r.exit.h) q.E
    (r.stop.payment b t) (fun _ => r.pier.payment a t) := by
  have := r.ring.ci
  have y := r.stop.age.choose_spec.prod.valid
  let p := r.choir.panes (a := r.stop.raw) q r.stop.valid
  exact playback y.ready (y.bench _) r.F.window_covers r.stock
    (r.choir.refuge _).resolves q.scales r.emulates p
    (fun i => r.stop.high (r.forget.obj i))
    b.ready.tails (fun _ => a.ready.tails)
    (r.stop.shines b) (r.arrayed a)
    ((r.stop.bridge b).fpre r.forget) (fun _ => ⟨r.pier.bridge a⟩) t

/-- Viewer comparison out to the row samples. -/
lemma sampled {w : Qty} (h : r.F.White w)
    {V : AF r.home.C.ac (f.E U)}
    (e : Nonempty (AI (a.focus.Γ (r.pier.eye h).p) V)) :
    ∃ j : r.cat.bup.Gather (U.ranked (fun _ => f.E U)) (fun _ => V),
      Nonempty (AI (b.focus.Γ (r.stop.eye h).p)
        ((acFunctor r.exit.h).seq (j.get.seq r.fold))) := by
  obtain ⟨q,d⟩ := r.truss
  have : Stable r.cat.bup.pre := r.stock.inPrint.valid.pre_stable
  let t := Pier.path r.F r.s w
  have i : AI (r.pier.payment a t) V :=
    (a.capture r.pier.tr t).trans e.some
  let E : AF (f.E (Loop.two U)) (U.ranked (fun _ => f.E U)).cat := q.E
  have g : ReturnsTo (A := fun _ => f.E U) r.cat.bup (acFunctor r.exit.h) E
      (r.stop.payment b t) (fun _ => r.pier.payment a t) :=
    r.returns a b q t
  have g' : ReturnsTo (A := fun _ => f.E U) r.cat.bup (acFunctor r.exit.h) E
      (b.focus.Γ (r.stop.eye h).p) (fun _ => V) :=
    g.redirect ⟨b.capture r.stop.tr t⟩ (fun _ => ⟨i⟩)
  have y := g'.descend r.fold d
  exact y

end Relay

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
