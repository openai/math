module

public import OAI.NumberTheory.ShaFiniteness.Cross.Readout
public import OAI.NumberTheory.ShaAV.SF.Assembly.Experiment

/- Modified from ShaFiniteness.Assembly.Project; see also credits in ShaFiniteness. -/

/-!
# Switch projection on a digit

At width d on horizontal sections, use the event probe links for
the experiment's switch tests. Project site flags to this tape via
the vertical digit readout.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Assembly
open OAI.NumberTheory.RankCircuits EC OAI.NumberTheory.HeckeWeil.AR Terminal

variable {u : ParamV} {a : ActDataV u} {n k : ℕ}

variable [TapeTheory] [FlagTheory.{1}]
namespace ExperimentV
variable (x : ExperimentV a n k) (S : Model a.script) {d : ℝ}

lemma cheap {A y} (h : S.meter.Ch A y) (t) : S.Cheap (cut y t) := by
  obtain ⟨z,_,rfl⟩ := h
  rw [Meter.eval, Meter.act, cut_gateAct, S.action]
  exact Tape.Cheap.motion (S.cheap_dial _ t) _

def projection (hd : 0 < d) (q : Nat.Primes) :
    Projection S.meter x.moves (S.V d).obj.Cut d where
  read := S.readout q d
  grade := S.grade_readout q hd.le
  add h h' := S.push_readout_cadd q hd.le (cheap S h) (cheap S h')
  gate g y z := by
    rw [Meter.act, S.action, S.push_readout_motion q hd.le, S.push_readout_motion q hd.le,
      pair_gateAct]
  dom := {z | (S.V d).Good z}
  lattice := (S.V d).lattice_good
  top_mem := (S.V d).good_top
  bot_mem := (S.V d).good_bot
  mem _ := (S.neutral_readout ..).good
  link i b := ((x.event i b).probe S.toCabinet d).link
  free i b y z h := by
    apply (x.event i b).free _ _ (S.neutral_readout ..) (S.neutral_readout ..)
    intro w _
    rw [← S.readout_motion, ← S.action, h ((x.event i b).gate w) (x.allowed i b w)]

def family (hd : 0 < d) : Family S.meter x.moves where
  d := d
  pos := hd
  M := (S.V d).obj.Cut
  proj := x.projection S hd
  limit := S.dist_push_readout_tendsto hd.le

end ExperimentV
end Assembly
end OAI.NumberTheory.ShaFiniteness
