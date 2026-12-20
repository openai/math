/- Changed for OAI.NumberTheory.EllipticRank: sparse legality port. -/
module
public import OAI.NumberTheory.RankCircuits.Dynamo.ShortExp
public import OAI.NumberTheory.RankCircuits.Polygon.Barrier
public import OAI.NumberTheory.RankCircuits.Dynamo.PulseWidth

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.Zoom
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

namespace Voice

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (v : Voice E V)


def f (t : ℝˢ) := Fuel.one v.row t
def perm := Permit.all v.p.retire

/-- Price at the activation. -/
def a (t : ℝˢ) := v.loss t (v.curve t)

/-- Distances on the trajectory. -/
def arcD (t s : ℝˢ) := (v.curve t).d (v.curve s)

/-- Squared speed. -/
def pace := (v.arcD 0 tick / hR)^2

@[legal] theorem legal_a : Legal v.a := by unfold a loss; legal

@[trop_trigger a] theorem a_nn (t) : 0 ≤ v.a t := Loss.nonneg ..
@[trop_trigger arcD] theorem arcD_nn (t s) : 0 ≤ v.arcD t s := Pt.d_nonneg ..
@[trop_trigger pace] theorem pace_nn : 0 ≤ v.pace := sq_nonneg _

theorem arcD_comm (t s) : v.arcD t s = v.arcD s t := Pt.d_comm ..

variable {t s : ℝˢ}

theorem fired (b : |t| ≤ horizon) :
    v.D.Fired v.perm v.S (.burn (v.f t) spring) (v.curve t) :=
  ((v.trail).mono (v.p.le_all le_rfl)).fired_stage
    ((centered_one _ _).mpr b) (fun _ _ => by simp)

theorem arcD_le (b : |t| ≤ horizon) (bs : |s| ≤ horizon) :
    v.arcD t s ≤ 2 * ρ (W^4) :=
  (v.session final_good (t:=t) (by trop)).diameter
    (v.session final_good (t:=s) (by trop)) (by simp)
    final_good.terminal_on final_good.terminal_on


theorem a_le (b : |t| ≤ horizon) : v.a t ≤ ρ (W^60) := by
  have m := (v.session final_good (t:=t) (by trop)).toll_le final_good.terminal_on
  rw [Instrument.toll, final_tag] at m
  change v.force t (v.curve t) ≤ _ at m
  rw [v.end_price] at m
  change ρ spring * v.a t ≤ _ at m
  xrtrop

theorem loss_curve (b : |t| ≤ horizon) (bs : |s| ≤ horizon) (d : |t-s| ≤ 1) :
    v.loss t (v.curve s) =ₐ[uR] cold (t-s) * v.a s := by
  change v.D.fire (v.f t) _ =ₐ[uR] _ * v.D.fire (v.f s) _
  have eq : v.D.penalty (v.f t) = v.D.penalty (v.f s) :=
    (Cooler.one (a:=s-t) (by cash)).pen _
  rw [Instrument.fire_apply,Instrument.fire_apply,eq,
    v.physics.pen0 (v.fired bs),add_zero,add_zero,f,f,
    Instrument.rate_one,Instrument.rate_one,cold,neg_sub]
  have a : v.D.Timed v.row s (v.curve s) :=
    v.physics.timed (v.fired bs) (by simp [f])
  have e := shortExp (x:=s-t) (by cash)
  xrtrop [a.heat (by trop) e] unfold [uR]

/-- Steady spacings and affine prices through accuracy better than any U-power. -/
structure Regular : Prop where
  spacing {t s t' s' : ℝˢ} :
    |t| ≤ horizon → |s| ≤ horizon → |t'| ≤ horizon → |s'| ≤ horizon →
    t-s = t'-s' → v.arcD t s =ₐ[uR] v.arcD t' s'
  price {t s t' s' : ℝˢ} :
    |t| ≤ horizon → |s| ≤ horizon → |t'| ≤ horizon → |s'| ≤ horizon →
    t-s = t'-s' → v.a t - v.a s =ₐ[uR] v.a t' - v.a s'


@[trop_unfold] def Midwatch (t : ℝˢ) : Prop := |t| ≤ 16*W^3

namespace Regular

variable {v} (p : v.Regular)
include p

variable (b : Midwatch t)
include b

private theorem rise {s : ℝˢ} (l : |s-t| ≤ tick) :
    v.a s - v.a t ≤ hR*(1 + v.a t)/uR^1000 := by
  have u : 0 < 1/uR^30000 := by trop
  have m := Polygon.step (f:=fun i => v.a (t + i*(t-s))) (by legal)
    (n:=powerN 0 22000) (by trop) (v.a t - v.a s + 1/uR^30000)
    (by
      intro i h
      have hs : i+1 ≤ powerN 0 22000 := by xrtrop +cash
      trop only [p.price
        (show |t+(i+1 : ℕˢ)*(t-s)| ≤ horizon by xrtrop +cash)
        (show |t+i*(t-s)| ≤ horizon by xrtrop +cash)
        (show |t| ≤ horizon by trop)
        (show |s| ≤ horizon by trop) (by xrtrop +cash)])
  rw [show t + (0:ℕˢ)*(t-s) = t by xrtrop +cash] at m
  xrtrop unfold [uR,hR]


theorem balance :
    v.a (t+tick) - v.a t =ₐ[uR] v.a t - v.a (t-tick) :=
  p.price (by trop) (by trop) (by trop) (by trop) (by trop)

theorem prices :
    v.a (t+tick) - v.a t ≺ hR * (1 + v.a t) ∧
    v.a (t-tick) - v.a t ≺ hR * (1 + v.a t) := by
  trop only [p.rise b (s:=t+tick) (by trop),p.rise b (s:=t-tick) (by trop),p.balance b]

end Regular

theorem pace_eq : hR^2 * v.pace = v.arcD 0 tick ^ 2 := by
  unfold pace; xtrop

theorem step_mod : v.arcD 0 tick ≼ₐ[uR] 1 := by
  xrtrop [v.arcD_le (t:=0) (s:=tick) (by trop) (by trop)] unfold [uR]

theorem Regular.step_sq {v : Voice E V} (p : v.Regular)
    (b : |t| ≤ horizon) (bs : |s| ≤ horizon) (l : s-t=tick) :
    v.arcD t s ^ 2 =ₐ[uR] hR^2 * v.pace := by
  have w := p.spacing b bs (t':=0) (s':=tick) (by trop) (by trop) (by trop)
  xtrop [v.step_mod,v.pace_eq]

theorem Regular.steps {v : Voice E V} (p : v.Regular) (b : Midwatch t) :
    v.arcD t (t+tick) ^ 2 =ₐ[uR] hR^2*v.pace ∧
    v.arcD t (t-tick) ^ 2 =ₐ[uR] hR^2*v.pace :=
  ⟨p.step_sq (by trop) (by trop) (by trop), by
    rw [arcD_comm]
    exact p.step_sq (by trop) (by trop) (by trop)⟩

end Voice
end OAI.NumberTheory.RankCircuits.Dynamo.Zoom
