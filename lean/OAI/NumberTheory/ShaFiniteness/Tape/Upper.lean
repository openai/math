module

public import OAI.NumberTheory.ShaFiniteness.Tape.Section
public import OAI.NumberTheory.ShaFiniteness.FS.Upper

/-!
# Upper semicontinuity of saturated sections
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Tape
open OAI.NumberTheory.HeckeWeil.AR Stage.Obj Filter Topology

variable {D : Script} {S : Square D} (t : Tape S)
variable {X Y : t.Cut} {B : t.Hist} {f : D.R} {s w : ℝ}

theorem tendsto_sec_gap [t.Register] [t.Saturation] {ι : Type*} {l : Filter ι} {Z : ι → t.Cut}
    (B w) (h : Tendsto Z l (𝓝 X)) :
    Tendsto (fun i => gap (t.sec B (Z i) w) (t.sec B X w)) l (𝓝 0) := by
  refine tendsto_gap_upper (f := fun Y => t.sec B Y w)
    (fun _ _ h => t.sec_mono B h w) (fun Y _ => ?_) h
  simp only [sec,t.sat_iInf,iInf_apply]
  exact inf_iInf

end OAI.NumberTheory.ShaFiniteness.Tape
