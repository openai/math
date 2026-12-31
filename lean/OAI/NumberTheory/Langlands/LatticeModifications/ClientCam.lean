module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Client
public import OAI.NumberTheory.Langlands.Orch.Camera.LowerCam
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.CameraPrint
public import OAI.NumberTheory.Langlands.ActionA.SoundBridge
import OAI.NumberTheory.Langlands.LatticeModifications.SceneWitness

/-! # Client camera in step coefficients -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open DG Orch

lemma Mint.Tails.ff {K} {Y : Mint K} (t : Y.Tails) {x y}
    (hx : Y.metal.ok x) (hy : Y.metal.ok y) :
    Function.Bijective (@Y.H0.map x y) := by
  have h := t.isEquiv.of_iso (Mint.Tails.retract (Y := Y)).symm
  exact ⟨@h.faithful ⟨x,hx⟩ ⟨y,hy⟩, @h.full ⟨x,hx⟩ ⟨y,hy⟩⟩

namespace PIT.Folio.Client

set_option backward.isDefEq.lazyProjDelta false

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
  {F : Folio M D ι} {L : Lab ι} {m : Seal.Mode}
  [Serre.Available.{0}] {A : Ac.{0}} [Tensor A]
  (c : F.Client L m A)

def lower : c.p.data.Bridge c.T c.Y.H0 :=
  c.amp.H0.some.soundBridge (t := c.sound)

abbrev cam : Camera c.t.data c.T F.Token :=
  (F.studio.test.printCam c.Y.metal c.post).lower c.lower

lemma clear [RoofLaw] (r : F.studio.test.Resolves) : c.cam.Clear := by
  have h := Test.print_clear c.post r fun a _ hx =>
    ⟨(c.amp.factor a).high hx.1,(c.amp.factor a).low hx.2⟩
  exact Camera.Clear.lower c.lower h fun k l => c.ready.tails.ff k l

lemma ok (x p) (h : F.roll.live x p) :
    c.cam.ok p (c.q.gauge.look.h.obj (F.X L m x)) :=
  Metal.ok.iso (c.q.gauge.ink.lift _).2 (c.ready.step x p h)

end PIT.Folio.Client
end OAI.NumberTheory.Langlands.LatticeModifications
