module

public import OAI.NumberTheory.ShaFiniteness.Activation.Scene
public import OAI.NumberTheory.ShaFiniteness.Activation.Fresh
public import OAI.NumberTheory.ShaFiniteness.Arch.Interface
public import OAI.NumberTheory.ShaFiniteness.Direct.Simple

/-!
# Slot offsets and blocks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Activation.Scene

open OAI.NumberTheory.RankCircuits EC Jets Param Stage OAI.NumberTheory.HeckeWeil.AR

variable [TapeTheory] [FlagTheory.{1}]
variable {E : Geo} {u : Param} {d : ActData E u} (c : Scene d)
variable (w : Workshop d (scale c.q)) (N : ℕ) [NeZero N]

def racks : Blocks c.Cut (Fin N) :=
  c.P.specAction.blocks (w.label N)

def offset : c.Flag :=
  (c.racks w N).flag (tilt N)

lemma cut_offset (t : ℝ) :
    cut (c.offset w N) t =
      (c.P.vert (Op.blocks (w.label N) {i | t ≤ tilt N i})).range :=
  c.P.specAction.cut_blocks_flag ..

lemma simple_offset : Simple (c.offset w N) :=
  (c.racks w N).simple_flag ..

lemma cap_offset : InCap (-r0) 0 (c.offset w N) :=
  (c.racks w N).mix_cap fun i =>
    ⟨anchor_mono (tilt_large i).le, anchor_mono (tilt_nonpos i)⟩

lemma fits_racks {x : c.Flag}
    (hx : ∀ t, c.P.Fresh w.probe (cut x t)) : (c.racks w N).Fits x :=
  fun t => (hx t).split _

end OAI.NumberTheory.ShaFiniteness.Activation.Scene
