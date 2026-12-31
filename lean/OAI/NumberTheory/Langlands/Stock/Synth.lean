module

public import OAI.NumberTheory.Langlands.Stock.Basic
public import OAI.NumberTheory.Langlands.WireSys.Amplifier.LiftAmp
public import OAI.NumberTheory.Langlands.PackOn.Stitch
public import OAI.NumberTheory.Langlands.TFun
public import OAI.NumberTheory.Langlands.WireTransverse
public import OAI.NumberTheory.Langlands.CutsRealization
public import OAI.NumberTheory.Langlands.AF.Scales
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Amplified stock on a passive heart

Common interface for horizontal cases: active synthesis over a model
of the passive wires. Restrict to small wires or act on the entire heart.
The amplifier respects movements of slots, and its restriction is still
a full amplifier.
-/

public section

namespace OAI.NumberTheory.Langlands.Stock

variable {K H : Ac.{0}} [Tensor K] [Tensor H] [Abel H] [Measured H] [TensorMeasured H]
  {S : Store.{0}} {B : ChartBook S}

/-- Active horizontal actor. -/
structure Console (m : TFun K H) (L : PackOn B K) where
  w : Stock H S
  amp : (WireSys.ofCategory H).Amplifier (L.after m) w.sys
  sound : w.Sound
  full : amp.Full
  dances : amp.Dances (.id S) w.ctrl.storage
  allSizes (r : ℝ) : 0 ≤ r → ∃ X, m.wireSys.mass X = r

attribute [instance] Console.sound

/-- Synthesis principle. -/
class Synth : Prop where
  create {K H : Ac.{0}} [Tensor K] [Tensor H] [Abel H] [Measured H] [TensorMeasured H]
      {S : Store.{0}} {B : ChartBook S} [QLinear H]
      (m : TFun K H) (d : m.SubquotDense) [m.wireSys.HasTransverse]
      (L : PackOn B K) (s : L.Small m.wireSys.mass) (a : L.Cofinal m.wireSys.mass) :
    Nonempty (Console m L)

namespace Console

variable {m : TFun K H} {L : PackOn B K} (x : Console m L) {X Y : H}

theorem unit : x.w.port.W = 1 := x.sound.unit

theorem rank_eq (X) : x.w.rank X = len H X :=
  (x.w.port.mass_eq _).symm.trans ((x.amp.base.mass_eq _).symm.trans ((len H).sb_top _))

theorem base_range (f : Mor X Y) : x.amp.base f.range = (x.w.F.map f).range := by
  rw [← Mor.push_top, ← Mor.push_top]
  exact (x.amp.base.app_map f _).trans (congrArg _ x.amp.base.app_top)

theorem base_sub (p : Sb X) : x.amp.base p = x.w.F.sub p :=
  (congrArg _ p.range_incl.symm).trans (x.base_range _)

theorem scales : x.w.F.Scales 1 := by
  refine AF.scales_one_iff_rk.mpr fun X Y f => ?_
  have h := x.amp.base.rk_app (X := Y) f.range
  rw [x.base_range] at h
  change (len _).sb _ / x.w.port.W = _ at h
  rw [x.unit, div_one] at h
  exact h

theorem faithful : x.w.F.Faithful := x.scales.faithful_one

end Console
end OAI.NumberTheory.Langlands.Stock
