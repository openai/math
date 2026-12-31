module

public import OAI.NumberTheory.Langlands.LatticeModifications.Look
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Abacus
public import OAI.NumberTheory.Langlands.LatticeModifications.LampSquare

/-!
# Pencil-frame calibration

For an actual packet frame through the look, draw the induced frame of the
pencil lamp, calibrated with it. On an abacus with the bill's own stamp
this also gives a calibrated frame of that abacus reading.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
open _root_.CategoryTheory DG Filter Probe PIT

set_option autoImplicit false

namespace Optic
variable {ι σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ ι}

section
variable (U : Studio ι) (L : Lab ι) (Y : Mint U.heart)

abbrev Draw :=
  (U.roll.post Y.up).Frame
    ((((U.stage L).gen .direct).post (U.look Y L .direct).h).post
      (U.test.observe _))

theorem draw [CanvasLaw] {b} (v : U.Valid L b) (g : Y.Good 1) :
    Nonempty (Draw U L Y) := by
  obtain ⟨i⟩ := (v.look .direct g).gen
  exact ⟨(v.toCorrect.shadow g).some.ofIso (Graph.Rep.isoPost i _)⟩

variable [RoofLaw] (p : U.test.Pencil d s)

abbrev lamp := U.lamp L .direct Y p

def screen :
    (lamp U L Y p).h ⋙ (Y.metal.portrait d).view ≅
      (U.look Y L .direct).h ⋙ U.test.observe _ ⋙ (Functor.whiskeringLeft ..).obj p.f :=
  Functor.isoWhiskerRight (DMap.hComp _ _) _ ≪≫
    Functor.isoWhiskerLeft _ (p.light_iso _)

def trace (t : Line ℚ d) :
    Light.trace (lamp U L Y p) t ≅
      (U.look Y L .direct).h ⋙ (U.test.atPacket _ (p.f.obj t)).h :=
  Functor.isoWhiskerRight (screen U L Y p) ((evaluation _ _).obj t)

def projected (a : Draw U L Y) :
    Light.Frame (lamp U L Y p) ((U.roll.via p.f).post Y.up) ((U.stage L).gen .direct) :=
  (a.via p.f).ofIso (((U.stage L).gen .direct).postIso (screen U L Y p))

end

variable [RoofLaw]
variable {I D : Type} [AddCommGroup D] {M : Machine I}
    (B : Playbill M D ι) (L : Lab ι) (Y : Mint B.reader.heart)
    {r : Ruler M D (Line ℚ d)}
    (c : r.Calibrated B.edict s) (a : Draw B.studio L Y)

def frame (cast : B.Cast) :
    Light.Frame (lamp B.studio L Y c.pencil)
      (((Abacus.mk B.stamp r).roll B).post Y.up)
      ((B.scene L).gen .direct) := by
  let z := projected B.studio L Y c.pencil a
  refine ⟨fun v => ⟨(z.vertex v).iso, ?_⟩, z.naturality⟩
  intro t u e h k
  refine ((z.vertex v).naturality e h k).trans ?_
  exact congrArg (fun f => _ ≫ Y.up.map f)
    (cast.map v (p := c.pencil.f.obj t) (q := c.pencil.f.obj u) (c.go e) h k)


/-- The calibration (definitional). -/
theorem project (cast : B.Cast) (v t h) :
    (frame B L Y c a cast).iso v t h =
      (trace B.studio L Y c.pencil t).app _ ≪≫ (a.vertex v).iso (c.pencil.f.obj t) h :=
  rfl

end Optic
end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
