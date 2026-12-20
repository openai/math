module

public import OAI.NumberTheory.ShaAV.SF.Activation.Scene
public import OAI.NumberTheory.ShaFiniteness.Activation.Fresh
public import OAI.NumberTheory.ShaAV.SF.Arch.Interface
public import OAI.NumberTheory.ShaFiniteness.Direct.Simple

/- Modified from ShaFiniteness.Activation.Offset; see also credits in ShaFiniteness. -/

/-!
# Slot offsets and blocks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Activation.SceneV

open OAI.NumberTheory.RankCircuits EC Jets ParamV Stage OAI.NumberTheory.HeckeWeil.AR

variable [TapeTheory] [FlagTheory.{1}]
variable {u : ParamV} {d : ActDataV u} (c : SceneV d)
variable (w : WorkshopV d (scale c.q)) (N : ℕ) [NeZero N]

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

end OAI.NumberTheory.ShaFiniteness.Activation.SceneV
