module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Spill

/-!
# Issuing a pumpable fee from a turn
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Filter AG Space

variable {R : Roster} {S : Shape R} {A : Ordnance S}


namespace Watermark

/-- Enough raw positivity geometry at this level. -/
structure Headroom (S : Shape R) (l : ℕ) : Prop where
  settled (b : Badge S R.home) : b.Settled l
  dry {A : Ordnance S} (X : A.Rig) (le : X.O.level = l) (b) : X.DryWidth b
  small {A : Ordnance S} (h : A.Armed) (X : A.Rig) (le : X.O.level = l) (d) :
    X.M.Yielding d → ∃ r > 0, X.Apertured d r

def Tall (S : Shape R) : Prop :=
  ∀ᶠ l in atTop, Headroom S l

end Watermark

namespace Ordnance
open Watermark

namespace Rig
variable {X : A.Rig} {a : Axle A.D S}
  {f : VHeight (X.O.param A.T)} {d : VDivR X.farm.param}

lemma turns_eval (hc : X.M.Captures f d) (V : ValEnv R.k)
    (x : X.M.space V.R) (hx) :
    VDivR.eval V x hx d = f V ⟨X.M.map.app x, hx⟩ :=
  congrFun (congrFun hc V) ⟨x,hx⟩

lemma turns_eff (ha : A.Armed) (hc : X.M.Captures f d) (hf : 0 ≤ f)
    (hr : RealCoeff.Rational d) : VDivR.Eff d := by
  obtain ⟨w⟩ := (ha.day_pump X).rows
  have e (v : X.farm.param.Touch) : 0 ≤ v.eval d :=
    (turns_eval hc v.A v.x v.hx).ge.trans' (hf _ _)
  exact w.eff hr (fun i => e (w.row i))

lemma issue [PlateauAPI R] (ha : A.Armed) (dry : X.DryWidth a.b)
    (turn : a.Turns X.screen A.T f) (hc : X.M.Captures f d)
    (rat : RealCoeff.Rational d) {r} (hr : 0 < r) (ap : X.Apertured d r) :
    X.Pumped a d := by
  have m (V : ValEnv R.k) (x : X.M.space V.R) :
      V.center (X.M.map.app x) = ptMap X.M.map (V.center x) := (ptMap_point ..).symm
  have eff := turns_eff ha hc turn.nonneg rat
  have dr := ap.drip hr dry (by
    intro v hn
    refine (turns_eval hc v.A v.x v.hx).trans (by_contra fun nz => hn ?_)
    have p := turn.support _ _ _ nz
    erw [m] at p
    exact p)
  refine ⟨dr, eff, dr.support ha eff, ?_, ?_, ?_⟩
  · intro V x hx i hp hn
    exact (turns_eval hc _ _ _).trans (turn.dry _ _ _ i ((m ..).trans hp) hn)
  · intro V x hx i z hp hi hz eq
    exact (turns_eval hc _ _ _).trans (turn.wet _ _ _ i _ ((m ..).trans hp) hi hz eq)
  · intro F C t s k g act w cp x i
    obtain ⟨y,rfl⟩ := Scene.strings_surjective x
    obtain ⟨p,hp⟩ := ((act.calibrated X).unique y.pilot i).exists
    rw [act.read_unscaled y hp (hp.param.symm ▸ act.nonzero)]
    exact (turns_eval hc _ _ _).trans (turn.pays w cp y i _ _ hp)

end Rig

lemma Armed.tendsto_level_watermark [ScreenAPI R] (ha : A.Armed) :
    Tendsto (fun X : A.Rig => X.O.level) atTop atTop := by
  obtain ⟨U,hu⟩ := ScreenAPI.any A.D S
  refine tendsto_atTop.2 fun l => ?_
  obtain ⟨X,-,hx⟩ := ha.above_screen hu l
  exact (eventually_ge_atTop X).mono fun _ h => hx.trans (Screen.level_le (Rig.screen_le h))

lemma Armed.pumped_plus [PlateauAPI R] [AxleLaw S] [ScreenAPI R] [BuildAPI R]
    (ha : A.Armed) (tall : Tall S) {a : Axle A.D S} (hg : a.Good) (hv : a.Viable) :
    ∀ᶠ X : A.Rig in atTop, ∃ d, X.Pumped a d ∧ ∃ r > 0, X.Apertured d r := by
  obtain ⟨l,hl⟩ := eventually_atTop.mp tall
  obtain ⟨U,hu,he⟩ := ScreenAPI.exhibit a.b hg.large
  obtain ⟨m,hm⟩ := AxleLaw.turn hg hv hu he
  obtain ⟨Y,uy,ly⟩ := ha.above_screen hu (max l m)
  obtain ⟨f,turn⟩ := hm Y.screen uy Y.nice.layer (le_of_max_le_right ly) A.T
  obtain ⟨_,_,_,_,w⟩ := hv
  obtain ⟨M,hM,loose,d,hc,yields⟩ := BuildAPI.build Y.nice.layer turn.verdant
    w.ne w.small (turn.nudge w A.N)
  let X : A.Rig := ⟨Y.O,Y.r,M,hM,loose,Y.high⟩
  have k : Headroom S X.O.level := hl _ (le_of_max_le_left ly)
  obtain ⟨r,hr,ap⟩ := k.small ha X rfl d yields
  have p : X.Pumped a d := Rig.issue ha (k.dry _ rfl _) turn hc yields.rational hr ap
  filter_upwards [eventually_ge_atTop X]
  rintro _ ⟨g⟩
  exact ⟨_, p.pull ha g (k.settled _), r, hr, ap.pull ha g⟩

end Ordnance

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
