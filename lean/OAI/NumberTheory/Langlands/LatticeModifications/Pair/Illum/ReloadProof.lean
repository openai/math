module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Song
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Ringing
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.ClipProof

/-! # Always reload here -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open DG _root_.CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

open Emission Supply PIT Probe Lab

variable [BareLaw] [Theme.GrowLaw] [BookLaw] [Price.InitialAPI]

namespace Relay
variable {I : Type} [Serre.Available.{0}] {f : Starlight} {U : UFrame I}
variable (r : Relay f U)

lemma projects (z) (hz : z ∈ r.home.L.tube) :
    ProjectsForward (f.accel r.c r.A r.F r.G r.i) (r.home.venue.P.price z) := by
  have := r.ring.ci
  have ben : r.home.venue.P.Bench (r.F.light r.s) :=
    (bareLaw f.K r.c).base.bench (r.ring.once.grown r.fits)
  have : Finite r.home.ι := inferInstanceAs (Finite r.F)
  exact projects_cat ben (r.ring.passport (bareLaw f.K r.c) r.fits) z hz

variable [Forge.DialLaw] [DayLaw] [CanvasLaw] [CastLaw]
    [PackLaw]
variable [Stock.StepLaw] [Law.PortCriterion]
variable [Db.Law]

lemma Case.reloading {r : Relay f U} (c : r.Case) (bf : f.Bright)
    (fast : ∀ i, ∃ t : Flash c.fade.showtime c.e.cast (c.setup.eye i), t.Upright) :
    ∃ s : Reload (f.accel r.c r.A r.F r.G r.i) c.k c.l c.op, s.reel = c.fade.showtime :=
  reloadable (k := c.k) (r := c.l) (u := c.op) (d := f.accel r.c r.A r.F r.G r.i) bf
    ⟨c.fade.showtime,c.same,
      Vinyl.tunes c.e.toEcho f.regionSeed c.fade c.script c.e.bank c.sound,
      fast⟩
    (soundly _ c.fade c.sound) r.projects

variable [CoreLaw] [MotionLaw] [Test.RFLaw] [Bare.Hand] [EdenLaw]

/-- As `Relay.trailer`, with the reloading rider. -/
lemma reload (bf : f.Bright) (a : r.H) {e : Spool f U}
    (k : Mount e a.focus) (l : Lens a.focus)
    {s : r.home.Scope} (v : s.Open) :
    Nonempty (Reload (f.accel r.c r.A r.F r.G r.i) k l v) := by
  have h := r.visit bf
  obtain ⟨b⟩ := h.src.find
  obtain ⟨d⟩ := h.tgt.find
  obtain ⟨p,t⟩ := h.visual
  let c : r.Case := ⟨a,e,k,l,s,v,p⟩
  refine ⟨(c.reloading bf (fun i =>
    Vinyl.flash e.toEcho f.regionSeed c.fade c.script _ e.bank c.sound
      (c.negative b d i ?_ ?_))).choose⟩
  · have day := CoreLaw.day bf.inert r.pier.age.choose_spec r.c
    apply (day.movie a).peer
    · exact congrArg r.F.pack (r.pier.width _).symm
    · exact i.rank.trans (r.pier.eye _).rank.symm
  · exact t b d _ _ ((r.slow.stop.width _).trans (r.stop.width _).symm)

end Relay

variable [Forge.DialLaw] [DayLaw] [CanvasLaw] [CastLaw]
    [PackLaw]
variable [Stock.StepLaw] [Law.PortCriterion]
variable [CoreLaw] [MotionLaw] [Test.RFLaw] [Bare.Hand] [EdenLaw]

theorem reloadLaw : ReloadLaw where
  go {_ _ _ _ _ A p s F G i c} bf h v :=
    Relay.reload ⟨p,s,A,F,G,i,h,v,c⟩ bf

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
