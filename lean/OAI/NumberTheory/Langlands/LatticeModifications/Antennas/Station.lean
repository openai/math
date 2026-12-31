module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Dial
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Abacus

/-! # Drawing onto a tuner -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open DG _root_.CategoryTheory

open PIT Probe

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
variable {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ ι}
variable (B : Playbill M D ι) (L : Lab ι) (a : Tuner B.edict d s)

/-- Canonical roll, with test arrows represented by the actual reel. -/
abbrev logbook := (Abacus.mk B.stamp a.ruler).roll B

abbrev station := ((B.scene L).sec .direct).C
abbrev seedsGen := (B.scene L).gen .direct
abbrev renderView (i : Mint B.reader.heart) : (station B L).Obj ⥤ B.test.Packet ⥤ i.metal.C.Obj :=
  (B.studio.look i L .direct).h ⋙ B.test.observe _

abbrev lineView (i : Mint B.reader.heart) :=
  renderView B L i ⋙ (Functor.whiskeringLeft ..).obj a.pencil.f

abbrev Render (i : Mint B.reader.heart) :=
  (B.roll.post i.up).Frame ((seedsGen B L).post (renderView B L i))

abbrev Glance (i : Mint B.reader.heart) :=
  ((logbook B a).post i.up).Frame ((seedsGen B L).post (lineView B L a i))

variable {B L}
variable {i : Mint B.reader.heart}

/-- Restrict any rendering. No change in the actual anchor iso. -/
def glance (c : B.Cast) (r : Render B L i) : Glance B L a i where
  vertex v := {
    iso t := (r.vertex v).iso (a.pencil.f.obj t)
    naturality := by
      intro t u f h k
      refine ((r.vertex v).naturality (a.pencil.f.map f) h k).trans ?_
      exact congrArg₂ (· ≫ ·) rfl <| congrArg i.up.map <|
        c.map v (p := a.pencil.f.obj t) (q := a.pencil.f.obj u)
          (a.calibrated.toRuns.go f) h k
  }
  naturality e t h k := r.naturality e (a.pencil.f.obj t) h k

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
