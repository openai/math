module

public import OAI.NumberTheory.ShaFiniteness.Assembly.Access
public import OAI.NumberTheory.ShaFiniteness.Assembly.Experiment
public import OAI.NumberTheory.ShaFiniteness.Assembly.Near
public import OAI.NumberTheory.ShaFiniteness.Assembly.Geometry
public import OAI.NumberTheory.ShaFiniteness.Activation.Interface

/-!
# A leaf trial and change to the actual charges
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Assembly
open OAI.NumberTheory.RankCircuits EC OAI.NumberTheory.HeckeWeil.AR Activation Terminal

variable [TapeTheory] [FlagTheory.{1}] [PriceTheory]
variable {E : Geo} {u : Param} {a : ActData E u} {n k : ℕ}

structure Leaf (a : ActData E u) (n k : ℕ) extends Experiment a n k where
  S : Model a.script
  menu : targetMenu ≤ S.menu
  T : TensorModel (here S)
  time : ℚ

namespace Leaf
variable (x : Leaf a n k)

abbrev scene : Scene a where
  S := x.S
  menu := x.menu
  q := x.time
  M := Word u n k
  α := Tags u n k
  l := x.l
  tag := x.read
  balanced := x.balanced
  entropy_lo := x.entropy.1
  entropy_hi := x.entropy.2

abbrev site := here x.S
abbrev s := scale x.time

lemma pos : 0 < x.s := scale_pos _

lemma len_signal : len x.scene.signal = 0 :=
  Assembly.len_signal x.site x.l

lemma cheap_signal : Lives x.S.cheapLattice x.scene.signal := by
  apply Lives.dil
  exact x.S.cheap_read _

lemma near : Near x.site x.time (x.test x.site) x.scene.dose.Q x.scene.cash := by
  have e (v) : x.scene.target v = dil x.s (x.test x.site v) := by
    unfold Scene.target Scene.marker Meter.f Experiment.test testR multiplier Param.ratio
    rw [dil_dil (by money) (by positivity), dil_dil x.pos.le (by money)]
    rw [show scale x.scene.q = x.s from rfl, div_eq_mul_inv, ← mul_assoc, ← mul_assoc]
    rfl
  apply Near.of_forall
  intro v
  rw [← e]
  refine (x.scene.near v).trans ?_
  rw [show x.scene.q = x.time from rfl]
  money

lemma signal_fee :
    -(x.s / 1e50) ≤ ∑ v, v.weight * pair (x.scene.dose.Q v) x.scene.signal :=
  x.near.signal x.len_signal (size_signal x.site x.l)
    (orthogonal_testR x.balanced x.T)

lemma event_fixed (i : Step n k) (b : Bool) (w) :
    x.scene.dose.Fixed ((x.event i b).gate w) := by
  apply x.scene.fixed
  exact x.l.mark_shift _

end Leaf
end Assembly
end OAI.NumberTheory.ShaFiniteness
