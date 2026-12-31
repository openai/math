module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Bench
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Optics
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Estimates
import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.LensLaw.LensAge
import OAI.NumberTheory.Langlands.GaloisReciprocity.PaneOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.AgeOps
import OAI.NumberTheory.Langlands.FlagOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Port.Bare

/-!
# The meter panes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Bench

open GaloisReciprocity

variable {K : Sky} {S : Static} {I : Type} [Fintype I]
  {F : Surface K S} {P : Palette S K.G I} {E : Engine F P}
  {k : Knobs} {q : I → Nat.Primes}
variable (j : Bench k E q)

variable (i : I)

theorem probe_range [Fintype K.G] :
    (j.probe i).InRange (-(2*k.r)) (2*k.r) :=
  (j.right i).flag_inRange (j.h.sensor_range ..)

theorem dry_range :
    (j.dry i).InRange (-(2*k.r)) (2*k.r) :=
  add_ramp_range j.h.r.le (j.h.lens.isAge_right j.h.slot (j.on i))
    (Screen.play_inRange _ (Rack.run_inRange _ _ (trim_range _ j.h.r.le)))

theorem dry_local :
    Discharge.Local (j.left i) P.dryPort (trim k.r (P.z i)) (j.dry i) := by
  refine ⟨Port.bare _, ramp k.r ((j.right i).flag (F.age _)), ?_, ?_⟩
  · rw [run_beamed_ramp j.h.slot]
    rfl
  · intro x
    rw [run_beamed_ramp j.h.slot]
    change Score.pair _ (Score2.ind ((j.left i).cut x)).toScore = _
    rw [← Beam.flag_ind]
    exact ramp_right j.h.slot j.h.lens (j.on i) j.h.r.le _

abbrev panel (g : K.G) : Beam (F.slot j.X) (F.slot (j.L.col .high g)) :=
  F.res (j.L.col_mask _ _)

variable (g l : K.G)

abbrev pane : Screen S :=
  (F.lens (shot (q i)) (j.L.col .high g) ((j.band i).col .high l)).screen

abbrev paneL : Beam (F.slot (j.L.col .high g)) (j.pane i g l) := F.left ..

abbrev paneR : Beam (F.slot ((j.band i).col .high l)) (j.pane i g l) := F.right ..

theorem pane_on :
    (shot (q i)).On (j.L.col .high g) ((j.band i).col .high l) :=
  (j.on i).mask (j.L.col_mask ..) ((j.band i).col_mask ..)

def focus : Beam (j.meter i) (j.pane i g l) :=
  j.h.focus.toHasFocus.focus (j.on i) (j.L.col_mask ..) ((j.band i).col_mask ..)

theorem focus_left {B} (U : (F.slot j.X).Flag B) :
    (j.focus i g l).flag ((j.left i).flag U) =
      (j.paneL i g l).flag ((j.panel g).flag U) :=
  j.h.focus.focus_flag_left ..

theorem focus_dry :
    (j.focus i g l).flag (j.dry i) =
      (j.pane i g l).play (S.run P.dryPort (trim k.r (P.z i))) +
        ramp k.r ((j.paneR i g l).flag (F.age _)) := by
  rw [focus, dry, right, (j.h.focus.isFocus ..).exact.flag_add, Beam.flag_play,
    flag_ramp, j.h.focus.focus_flag_right, j.h.slot.res_age]

variable [Fintype K.G]

theorem focus_probe :
    (j.focus i g l).flag (j.probe i) =
      (j.pane i g l).play (trim k.r (P.y i l)) +
        ramp k.r ((j.paneR i g l).flag (F.age _)) := by
  rw [focus, probe, right, j.h.focus.focus_flag_right, j.h.panel_sensor, beam_ramp_play j.h.slot]

theorem panes :
    Split (j.meter i) (fun p : K.G × K.G => j.pane i p.1 p.2) (fun p => j.focus i p.1 p.2)
      (fun p => (shot (q i)).area (j.L.col .high p.1) ((j.band i).col .high p.2) /
        (shot (q i)).area j.X (j.Y i)) :=
  j.h.focus.focus_split (j.on i)
    ((shot (q i)).panes_prod (j.L.partition ..) ((j.band i).partition ..))

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Bench
