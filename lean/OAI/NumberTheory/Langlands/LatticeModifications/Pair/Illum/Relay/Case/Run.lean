module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Relay.ShowCase
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Hear
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Vinyl
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Trailer
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Tuning

/-! # Running a path -/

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
variable [Db.Law]
variable [Forge.DialLaw] [DayLaw] [CanvasLaw] [CastLaw] [Test.RFLaw]
    [PackLaw] [BareLaw] [Bare.Hand] [EdenLaw]

namespace Case
variable {r} (c : r.Case) (b : r.L) (d : r.R) (i : c.s.Eye)

abbrev white := (show r.F.White i.w from i.ok.live)

lemma negative
    (p : Nonempty (AI (c.a.focus.Γ i.p)
      (c.a.focus.Γ (r.pier.eye (c.white i)).p)))
    (v : c.path.reel.Visual
      (b.focus.Γ (r.slow.stop.eye (c.white i)).p)
      (d.focus.Γ (r.stop.eye (c.white i)).p)) :
    Vinyl c.e.toEcho f.regionSeed c.fade c.script (c.setup.eye i) := by
  let h := c.white i
  let a := harp c.a.sharp c.l i c.e
  have e := (r.slow.echoes c.a b h).peer (a := a) c.e p
  obtain ⟨k,t,song⟩ := e
  obtain ⟨j,u⟩ := r.sampled c.a d h ⟨p.some.symm⟩
  refine ⟨_,k,disc_enter c.e.toEcho f.regionSeed c.fade (c.setup.eye i) _ k t,⟨j,?_⟩,
    fun u => song (fun z => u z.1 z.2)⟩
  have x := v.through (b := r.closer) u
  exact x


lemma run
    (p : ∀ i : c.s.Eye, Nonempty (AI (c.a.focus.Γ i.p)
      (c.a.focus.Γ (r.pier.eye (c.white i)).p)))
    (v : ∀ i : c.s.Eye, c.path.reel.Visual
      (b.focus.Γ (r.slow.stop.eye (c.white i)).p)
      (d.focus.Γ (r.stop.eye (c.white i)).p)) :
    Nonempty (Trailer (f.accel r.c r.A r.F r.G r.i) c.k c.l c.op) :=
  ⟨c.fade.showtime,c.same,
    Vinyl.tunes c.e.toEcho f.regionSeed c.fade c.script c.e.bank c.sound,
    fun i => Vinyl.flash c.e.toEcho f.regionSeed c.fade c.script _ c.e.bank c.sound
      (c.negative b d i (p i) (v i))⟩


end Case
end Relay

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
