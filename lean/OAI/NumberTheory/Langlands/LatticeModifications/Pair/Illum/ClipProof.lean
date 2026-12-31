module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Relay.Case.Run
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.ClipLaw.Clip
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Visit

/-! # Producing the trailer -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


open DG Probe

variable [CoreLaw] [MotionLaw] [BareLaw] [Theme.GrowLaw]

namespace Relay
variable {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight} {U : UFrame I}
variable (r : Relay f U) (bf : f.Bright)
include bf

lemma visit : Visit f (Loop.two U) r.F r.c r.s r.slow.n r.fast.n r.walk :=
  Visit.walk bf.inert (bareLaw f.K r.c).toBasicLaw r.ring.twice
    (r.ring.slow_fits r.fits) (r.ring.fast_fits r.fits) (Loop.cross r.fits r.fits)

end Relay

variable [Forge.DialLaw] [DayLaw] [CanvasLaw] [CastLaw] [Test.RFLaw]
    [PackLaw] [Bare.Hand] [EdenLaw]

lemma Relay.trailer {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight} {U : UFrame I}
    (r : Relay f U) (bf : f.Bright) (a : r.H) {e : Spool f U}
    (k : Mount e a.focus) (l : Lens a.focus)
    {s : r.home.Scope} (v : s.Open) :
    Nonempty (Trailer (f.accel r.c r.A r.F r.G r.i) k l v) := by
  have h := r.visit bf
  obtain ⟨b⟩ := h.src.find
  obtain ⟨d⟩ := h.tgt.find
  obtain ⟨p,t⟩ := h.visual
  let c : r.Case := ⟨a,e,k,l,s,v,p⟩
  refine c.run b d (fun i => ?_) (fun i => ?_)
  · have day := CoreLaw.day bf.inert r.pier.age.choose_spec r.c
    apply (day.movie a).peer
    · exact congrArg r.F.pack (r.pier.width _).symm
    · exact i.rank.trans (r.pier.eye _).rank.symm
  · exact t b d _ _ ((r.slow.stop.width _).trans (r.stop.width _).symm)


theorem clipLaw : ClipLaw where
  trailer {_ _ _ _ _ A p s F G i c} bf h v :=
    Relay.trailer ⟨p,s,A,F,G,i,h,v,c⟩ bf

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
