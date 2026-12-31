module
public import OAI.NumberTheory.Langlands.UFrame.Temperature
public import OAI.NumberTheory.Langlands.DG.Performance.Splash
public import OAI.NumberTheory.Langlands.Reservoir.River.Rock
public import OAI.NumberTheory.Langlands.Reservoir.ReservoirCool
public import OAI.NumberTheory.Langlands.LatticeModifications.Wind
import OAI.NumberTheory.Langlands.Reservoir.ReservoirRate
import OAI.NumberTheory.Langlands.Cloud.CloudZoom
import OAI.NumberTheory.Langlands.Wires.Running.PanelZoom.AperturePeriod

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Reservoir
open scoped Ac

namespace River
open LatticeModifications Bench Filter
variable {I : Type} (R : River I) (U : UFrame I)

open DG
variable [Serre.Available.{0}] [Wires.ExtensionKit.{0, 0}]
  (w : Width) [Db.Law] [U.CI] [BUP.Law]
  (q : (R.eye U w).Watts)
  (s : Performance (D U R.P w) (R.thread U))
  (amp : q.wick.Amplifies (R.eye U w).coin s)
  {a b : R.thread U} {g : Mor a b} {d : ℝ} (h : R.Rock U g d)

local notation "P" => R.P
local notation "Q" => dPrice U P w

include amp h

theorem rock_display :
    (Q).Display Q (s.actor a).h ∧ (Q).Display Q (s.actor b).h :=
  ⟨s.actor_display Q ((congrArg ((Q).Factor Q _) h.wt₁).mp (amp.factor a)),
    s.actor_display Q ((congrArg ((Q).Factor Q _) h.wt₂).mp (amp.factor b))⟩

theorem splash_gauge [Brew] :
    GaugeFee U P w d (fun X => (Q).cost (s.splash g X)) := by
  obtain ⟨ha, hb⟩ := R.rock_display U w q s amp h
  refine ⟨s.fee g ha hb, fun M => ?_⟩
  let x := fill U P w M
  refine (s.cost_splash Q g amp.rise.some x).trans ?_
  have hr := Thread.tendsto b
  rw [h.wt₂] at hr
  let f := q.stage.map (aid x) g
  suffices (Q).cost ((Db.stepUp U (ap P w)).map f.cat) =
      2 * U.gauge P M d / w from this
  dsimp only [f]
  erw [← (R.eye U w).plan.map_aid x, q.stage_map]
  apply rate U P w M hr
  filter_upwards [h.annual] with i hi
  exact Wires.Running.PanelZoom.period_cost w ((R.A i).panelZoom w (q i)) hi (x.rep i)

theorem hot_splash [Brew] (X : (D U P w).Obj) (z : s.splash g X = 0) : Hot U P w d X := by
  obtain ⟨ha, hb⟩ := R.rock_display U w q s amp h
  exact UFrame.hot_iff.mpr ⟨_, R.splash_gauge U w q s amp h, s.cost_of_zero g ha hb X z⟩

end River
end OAI.NumberTheory.Langlands.Reservoir
