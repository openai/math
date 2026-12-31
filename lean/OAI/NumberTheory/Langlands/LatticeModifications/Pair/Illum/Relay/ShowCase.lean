module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Relay.Sample
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Ovation
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Laces
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Flick
public import OAI.NumberTheory.Langlands.BookUtil

/-! # Preparing to run -/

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

structure Case [Db.Law] where
  a : r.H
  e : Spool f U
  k : Mount e a.focus
  l : Lens a.focus
  s : r.home.Scope
  op : s.Open
  path : Flick r.left r.right r.walk

variable [Forge.DialLaw] [DayLaw] [CanvasLaw] [CastLaw]
    [PackLaw]

lemma m_now : r.cat.bup.MatchesNow (fun _ => r.home.venue.P.price r.F.cone.base) :=
  r.stock.inPrint.family_matches r.F.cone.base_mem

lemma lenient : r.cat.bup.Lenient :=
  letI := r.ring.ci
  r.m_now.lenient

variable [BareLaw]

lemma scores : r.cat.bup.RepBulk r.score :=
  r.issued.repBulk r.lenient

def encoreIso : r.flatScore.post r.exit.h ≅ r.scores.load.post r.cat.bup.q.h :=
  (r.issued.unique ⟨_,r.scores.iso,⟨Iso.refl _⟩⟩ r.lenient).some

abbrev bulk := r.scores ()

abbrev strip : Reel.Film r.cat.bup := ⟨_,r.bulk⟩
abbrev dub := Reel.castDub _ (r.lenient.valid.evExact r.lenient.thin)

@[instance_reducible]
def closer : Matinee r.right.seed r.strip.get where
  play := acFunctor r.exit.h
  atSeat := acIso (Graph.Rep.isoAt r.encoreIso ())

lemma sends (s : r.Script) : r.closer.Sends (r.right.song s)
    (r.dub.map r.strip r.strip (fun i => r.home.song (fun j => s ⟨i,j⟩))) :=
  r.encoreIso.hom.naturality (i := ()) (j := ()) s

variable [Db.Law]
namespace Case
variable {r} (c : r.Case)

abbrev setup := c.k.setup c.l c.op

@[instance_reducible]
def fade : Crossfade c.setup.player r.cat.bup r.left.seed where
  dub := r.dub
  bulk := r.bulk
  rowBulk := fun v => sits c.k c.l c.op r.F.cone.base_mem v r.m_now r.bulk
  enter := r.slow.reel
  leave := c.path.reel.seq r.closer

abbrev script (_ : r.Case) (u : Crossfade.Song f.W.stored f.regionSeed I) :=
  r.left.song (fun p => u p.1 p.2)

lemma sound : c.fade.Sound (c.e.toEcho.socket f.regionSeed) c.script where
  enter u := by
    have h := r.slow.plays u
    erw [← anthem c.k c.l c.op c.a.sharp u] at h
    exact h
  exit u := by
    let s : r.Script := fun p => u p.1 p.2
    have h := (c.path.sounds s).seq (r.sends s)
    have eq : (fun i => r.home.song (fun j => s ⟨i,j⟩)) =
        (fun i => c.setup.player.play (c.e.chime (u i))) :=
      funext fun i => (anthem c.k c.l c.op c.a.sharp (u i)).symm
    erw [eq] at h
    exact h

set_option backward.isDefEq.respectTransparency.types false in
lemma same : Directs (c.fade.enter.seq c.fade.leave) (f.accel r.c r.A r.F r.G r.i) := by
  have h₁ : Directs r.slow.reel r.slow.go := ⟨Iso.refl r.slow.go.h⟩
  have h₂ : Directs r.closer r.exit := ⟨Iso.refl r.exit.h⟩
  have h := h₁.seq (c.path.directs.seq h₂)
  exact h

end Case

end Relay

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
