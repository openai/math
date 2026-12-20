module

public import OAI.NumberTheory.ShaAV.SF.Assembly.Access
public import OAI.NumberTheory.ShaAV.SF.Assembly.Experiment
public import OAI.NumberTheory.ShaFiniteness.Assembly.Near
public import OAI.NumberTheory.ShaAV.SF.Assembly.Geometry
public import OAI.NumberTheory.ShaAV.SF.Activation.Interface

/- Modified from ShaFiniteness.Assembly.Leaf; see also credits in ShaFiniteness. -/

/-!
# A leaf trial and change to the actual charges
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Assembly
open OAI.NumberTheory.RankCircuits EC OAI.NumberTheory.HeckeWeil.AR Activation Terminal

variable [TapeTheory] [FlagTheory.{1}] [PriceTheory]
variable {u : ParamV} {a : ActDataV u} {n k : ℕ}

/-- A batch at a leaf scale in the fixed model. -/
structure LeafV (a : ActDataV u) (n k : ℕ) extends ExperimentV a n k where
  S : Model a.script
  menu : targetMenu ≤ S.menu
  T : TensorModel (hereV S)
  time : ℚ

namespace LeafV
variable (x : LeafV a n k)

abbrev scene : SceneV a where
  S := x.S
  menu := x.menu
  q := x.time
  M := WordV u n k
  α := TagsV u n k
  l := x.l
  tag := x.read
  balanced := x.balanced
  entropy_lo := x.entropy.1
  entropy_hi := x.entropy.2

abbrev site := hereV x.S
abbrev s := scale x.time

lemma pos : 0 < x.s := scale_pos _

abbrev signal : x.S.State := signalV x.site x.l

lemma show_signal :
    x.scene.showFlag x.signal = dil (shrinkV u) (x.scene.showFlag x.scene.signal) := by
  have e : x.signal = dil (shrinkV u) x.scene.signal :=
    (dil_dil (by money) (by positivity) _).symm
  rw [e]
  exact (x.S.embed_realize x.scene.slot).toPush.push_dil ..

lemma len_signal : len x.signal = 0 :=
  Assembly.len_signalV x.site x.l

lemma cheap_signal : Lives x.S.cheapLattice x.signal := by
  apply Lives.dil
  exact x.S.cheap_read _

lemma near : Near x.site x.time (x.test x.site) x.scene.dose.Q x.scene.cash := by
  have e (v) : x.scene.target v = dil x.s (x.test x.site v) := by
    unfold SceneV.target SceneV.marker Meter.f ExperimentV.test testRV multiplierV Param.ratio
    rw [dil_dil (by money) (by positivity), dil_dil x.pos.le (by money)]
    rw [show scale x.scene.q = x.s from rfl, div_eq_mul_inv, ← mul_assoc, ← mul_assoc]
    rfl
  apply Near.of_forall
  intro v
  rw [← e]
  refine (x.scene.near v).trans ?_
  rw [show x.scene.q = x.time from rfl]
  money

/-- Although the marker charge on the slot only approximates the ideal leaf charge
(after scale and cash adjustments), its pairing with the signal vanishes exactly:
they live on disjoint blocks. -/
lemma signal_fee : (∑ v, v.weight * pair (x.scene.dose.Q v) x.signal) = 0 := by
  refine Finset.sum_eq_zero fun v _ => ?_
  have marker : x.T.block.On x.l.mark.bits (x.scene.marker v) :=
    x.T.ch_on (x.scene.S.meter.ch_f u.base (x.scene.balanced v) (x.scene.l.mark.dep.map _))
  have on : x.T.block.On x.l.mark.bits (x.scene.dose.Q v) :=
    ((marker.dil _).shift _).round _
  refine mul_eq_zero_of_right _ ?_
  refine (x.T.block.pair_eq (Finset.disjoint_coe.mpr x.l.disj.symm) on
    (x.T.ch_on (ch_signalV x.site x.l))).trans ?_
  exact mul_eq_zero_of_right _ x.len_signal

lemma event_fixed (i : Step n k) (b : Bool) (w) :
    x.scene.dose.Fixed ((x.event i b).gate w) := by
  apply x.scene.fixed
  exact x.l.mark_shift _

end LeafV
end Assembly
end OAI.NumberTheory.ShaFiniteness
