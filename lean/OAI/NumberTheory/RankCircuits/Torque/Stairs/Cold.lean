/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Stairs.Thin
public import OAI.NumberTheory.RankCircuits.Torque.Stairs.Track
public import OAI.NumberTheory.RankCircuits.Torque.Stairs.Stats
public import OAI.NumberTheory.RankCircuits.Rectangle.Eval
public import OAI.NumberTheory.RankCircuits.Rectangle.Port

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth ScaleSeq Stairs HX HX.Obj
set_option synthInstance.maxSize 4096

namespace Station
open Params Chassis Sheets Plates Trial Factory
variable (z : Station) (s : Slot)

def suffixX (r : ℝˢ) : (z.X s).Sub := (z.res s (s.thin r)).ker

@[legal] lemma legal_suffixX : Legal z.suffixX := by unfold suffixX; legal

def rampX := ramp (z.suffixX s)

@[legal] lemma legal_rampX : Legal z.rampX := by unfold rampX; legal

lemma rampX_box : (z.rampX s).box (1/2) := box_ramp

variable {s} (hs : z.Live s)
include hs

lemma suffixX_nested : Nested (z.suffixX s) := by
  intro r q hr hq e
  exact ker_le (z.res_comp hs (s.thin_le q) (s.thin_mono hr hq e))

lemma rampX_follows : Follows (z.suffixX s) (z.rampX s) :=
  (z.suffixX_nested hs).follows

lemma suffixX_dim {r} (hr : Stairs.StairFrac r) :
    (z.suffixX s r).dim = (1-z.G.res r)*(z.X s).dim := by
  rw [suffixX,ker_dim (z.res_surj hs (s.thin_le r)), z.dim_X hs,
    z.dim_X (hs.mono (s.thin_le r)), s.res_thin hr (by trop)]
  ring

lemma rampX_fair : Fair (z.suffixX s) (z.rampX s) :=
  (z.suffixX_nested hs).fair (fun _ => z.suffixX_dim hs)

lemma rampX_res {t} (e : t ≤ s) :
    (z.rampX s).Via (z.res s t) (z.rampX t) := by
  refine (z.rampX_follows hs).via (z.rampX_follows (hs.mono e)) fun r _ => ?_
  exact move_ker ((z.res_comp hs e (t.thin_le r)).trans
    (z.res_comp hs (s.thin_le r) (Slot.thin_both e r)).symm)

lemma rampX_br {A} (a : z.CheapB A) :
    (z.rampX s).Via (z.br s A) (z.rampX s) :=
  (z.rampX_follows hs).via (z.rampX_follows hs) fun r _ =>
    move_ker (z.res_br hs (s.thin_le r) a)

lemma rampX_ver {A} (a : z.Cheap A) :
    (z.rampX s).Via (z.ver s A) (z.rampX s) :=
  z.rampX_br hs (by simpa)

lemma rampX_rad (x) :
    (z.rampX s).Via (z.rad s x) (z.rampX s) :=
  (z.rampX_follows hs).via (z.rampX_follows hs) fun r _ =>
    move_ker (z.res_rad hs (s.thin_le r) x)

end Station
end OAI.NumberTheory.RankCircuits.Square
