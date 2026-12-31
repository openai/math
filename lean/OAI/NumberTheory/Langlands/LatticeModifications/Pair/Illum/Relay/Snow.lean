module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Rise
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.IceblinkAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Splice
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.MovieLaw.Movie
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.TakeLaw.Take
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Receipt
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Relay.Case.Run

/-! Frozen acceleration case -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open DG _root_.CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

open Emission Supply PIT
variable {I : Type} [Serre.Available.{0}] {f : Starlight} {U : UFrame I}

namespace Relay
variable (r : Relay f U)

abbrev entry :=
  Gear.ofMap r.slow.go

abbrev tail :=
  (Gear.ofMap r.walk).seq (Gear.ofMap r.exit)

abbrev accelerate :=
  r.entry.seq r.tail

theorem accelerate_code :
    r.accelerate.code = f.accel r.c r.A r.F r.G r.i := by
  simp only [accelerate,entry,tail,Gear.seq_code,Gear.ofMap_code]
  rfl

variable [Db.Law] [BUP.Law] [U.CI]

structure Snow where
  play : r.Case
  left : r.L
  right : r.R
  one : Currency play.a.ready.tails left.ready.tails (f.slow r.slow.r)
  truss : r.Truss
  delta : AI (.id _) (r.fold.seq truss.E)
  two : Currency left.ready.tails (f.vault_tails U) truss.E

namespace Snow

variable {r} (s : r.Snow)

def fee : AI s.play.e.cast.loc ((f.slow r.slow.r).seq s.truss.E) :=
  viaFlat s.truss.E s.delta

abbrev post := s.one.pays.splice s.two.pays s.fee


@[implicit_reducible]
def pin : Flick r.left r.right r.walk :=
  let p := s.play.path
  let j := p.directs.some.symm
  let i : AI (acFunctor r.walk.h) p.reel.play :=
    ⟨fun x => acIso (j.app x), fun a => j.hom.naturality a⟩
  { reel := ⟨acFunctor r.walk.h, (i.app _).trans p.reel.atSeat⟩
    directs := ⟨Iso.refl r.walk.h⟩
    sounds := by
      intro t
      change (acFunctor r.walk.h).map _ ≫ₐ (i.app _).hom ≫ₐ p.reel.atSeat.hom =
        ((i.app _).hom ≫ₐ p.reel.atSeat.hom) ≫ₐ _
      erw [← Mor.seq_assoc,i.natural,Mor.seq_assoc,p.sounds,Mor.seq_assoc] }

abbrev curedPlay : r.Case := { s.play with path := s.pin }


variable [Forge.DialLaw] [DayLaw] [MovieLaw] [Gear.Gels]

abbrev old (i : s.play.s.Eye) := s.play.a.focus.gaze i.p

abbrev new (i : s.play.s.Eye) :=
  s.left.focus.gaze (r.slow.stop.eye (s.play.white i)).p

lemma depart (bf : f.Bright) (i : s.play.s.Eye) :
    (s.old i).code = (s.play.a.focus.gaze (r.slow.start.eye (s.play.white i)).p).code ∧
    ∃ k : Gear r.cat.book.C (f.vault U).metal.C,
      r.cat.bup.Via (f.bankvault U) id (fun _ => (s.old i).code) k.code ∧
      Nonempty (PrismGel s.two.pays (s.new i) r.tail k) := by
  obtain ⟨h,q,v,g⟩ := MovieLaw.path r bf s.play.a s.left s.right i
    (s.play.white i) s.truss s.two
  refine ⟨h,.ofMap q,by rw [Gear.ofMap_code]; exact v,?_⟩
  have e : ((s.new i).seq (.ofMap s.two.post)).code = (r.tail.seq (.ofMap q)).code := by
    rw [Gear.seq_code,Gear.ofMap_code, Gear.seq_code r.tail,Gear.ofMap_code,
      tail,Gear.seq_code (.ofMap r.walk),Gear.ofMap_code,Gear.ofMap_code]
    exact g
  obtain ⟨_,u⟩ := Gear.Gels.code.mp e
  exact ⟨_,u⟩

end Snow
end Relay

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
