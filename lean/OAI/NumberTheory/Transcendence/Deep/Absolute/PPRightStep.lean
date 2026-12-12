module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPRight
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPSky

/-! Construction of the right portion of the absolute comparison. -/

public section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Deep.Period

open Deligne Weave

variable [PM.Primitive.{1,0}]
    [ValCompactness]
    [SiteTower.Continuity.{1,1,0,0,0}]
    [Tray.U.ConstLocality.{0,0,0,0,0,0}]

lemma fraction_good (p : ℕ) [Fact p.Prime] :
    Good (rAct p).ops (periodsOps p) (Fraction p) := by
  unfold Fraction
  rw [locH_eq]
  exact (cash_good p).fraction (loc_preserves p).morph (loc_ni p)
    (periods_bijective p)

theorem RightOK.assemblyStep [RatioBlowup] [ValDensity] :
    RightOK where
  good p _ := ((fraction_good p).ascend (fun L => (r_sky p L).mv)
    (r_bdd p)).pre (sn_preserves p).extend.morph

end OAI.NumberTheory.Transcendence.Deep.Period
