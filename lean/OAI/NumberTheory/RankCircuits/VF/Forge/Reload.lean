/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module
public import OAI.NumberTheory.RankCircuits.VF.Forge.Sublimate
public import OAI.NumberTheory.RankCircuits.VF.Forge.Forecast

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.VF.Forge

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096


/-- Response-crossing offset. -/
@[trop_unfold] abbrev lag := (Q 33000000)⁻¹

/-- Large price on mass jumps. -/
@[trop_unfold] abbrev ridge := Q 32000000

theorem ridge_pos (z : Archive) : 0 < z.main.G.res ridge := by xrtrop

theorem lag_mod (z : Archive) : z.main.G.Mod lag := by xtrop

section

variable {z : Archive} {κ : HX.Sig z.main.G} {C : HX z.main.G κ} {V : C.Obj}

/-- Increased scores by `2 lag` (clipped). -/
def bump (X : V.Flag) := ((X.shift lag (lag_mod z)).shift lag (lag_mod z)).clip
  amplitude (main_cap z)

@[legal] theorem legal_bump : Legal (bump (V:=V)) := by unfold bump; legal

theorem bump_box (X : V.Flag) : (bump X).box amplitude :=
  Flag.clip_box (by trop)

theorem bump_cut (X : V.Flag) {t} (ht : dial.Inside t) :
    (bump X).cut t = X.cut (t-lag-lag) := by
  have a := ht.1; have b := ht.2
  rw [dial_mesh.lo] at a; rw [dial_mesh.hi] at b
  rw [bump,Flag.cut_clip,ite_eq_right b.not_gt,ite_eq_right a.not_ge,Flag.cut_shift,Flag.cut_shift]

/-- Ridge price. -/
def jump (W X : V.Flag) := z.main.G.res ridge * (W.over X / V.volumeUnit)

theorem jump_nonneg (W X : V.Flag) : 0 ≤ jump W X :=
  mul_nonneg (ridge_pos z).le (div_nonneg (W.over_nonneg X) V.volumeUnit_pos.le)

theorem bump_jump {X : V.Flag} (h : X.box amplitude) :
    jump (bump X) X =ₐ[z.main.G.res mist.v] 0 := by
  let Y := (X.shift lag (lag_mod z)).shift lag (lag_mod z)
  have xy : X ≤ Y := by
    intro t
    rw [Flag.cut_shift,Flag.cut_shift]
    exact X.antitone (by trop)
  have by' : bump X ≤ Y := by
    intro t
    rw [bump,Flag.cut_clip]
    split
    · exact bot_le
    split
    · next e => rw [← h.low e]; exact xy t
    · exact le_rfl
  have b := Flag.over_mono_left by' X
  rw [Flag.over_eq Y,sup_eq_left.mpr xy,Flag.tr_shift,Flag.tr_shift] at b
  have l : 0 ≤ z.main.G.res lag := by xrtrop only
  have k : jump (bump X) X ≤ z.main.G.res ridge * (2 * z.main.G.res lag) := by
    apply mul_le_mul_of_nonneg_left _ (ridge_pos z).le
    rw [div_le_iff₀ V.volumeUnit_pos]
    cash only [b,l,V.dim_le_volumeUnit]
  xrtrop only [k,jump_nonneg (bump X) X]

end

variable {z : Archive} {s : Slot}
variable [PlaceAPI]

variable {p : Pair} {X : Wind z} {Y : Flurries z p}
variable {Z : Core z} {R : Wind z} {T : Flurries z p}

/-- Cut price on crossed data, chosen cellwise. -/
def strike (Z : Core z) (R : Wind z) (t : ℝˢ) :=
  (z.hReg low0_low).expense (R.cut t) +
    z.main.G.res lever * z.vf.debt (Z.cut t) +
    z.main.G.res ridge * (((bump Z).cut t).leak (Z.cut t) / z.vf.space.volumeUnit)

@[legal] theorem legal_strike : Legal (strike (z:=z)) := by unfold strike; legal

variable {u : dial.Pick}

/-- Cell minimization controls the rounded joint cost. -/
theorem round_less (k : u.Minimizes (strike Z R)) (b : Z.box amplitude) (r : R.box amplitude) :
    fuel (Z.round u) (R.round u) + jump ((bump Z).round u) (Z.round u) ≤
      fuel Z R + jump (bump Z) Z := by
  have high (X : Wind z) : highCost z X = X.lift (z.hReg low0_low).expense :=
    (z.hReg low0_low).charge_eq X
  unfold fuel SQ.Setup.deficit jump
  rw [high,high]
  layer t
  rw [(box_dial r).cut_round,(box_dial b).cut_round,(box_dial (bump_box Z)).cut_round]
  have i := k.snap t
  unfold strike at i
  cash only [i]

theorem round_clean {c} (clean : z.vf.CleanFlag c Z) (b : Z.box amplitude) (u : dial.Pick) :
    z.vf.CleanFlag c (Z.round u) := by
  refine ⟨(dial_box (Z.round_on u)).fits (gust_cap.mono (gust_f z).le), fun t => ?_⟩
  rw [(box_dial b).cut_round]
  exact clean.cut _

theorem round_portrait {V} (port : z.vf.Portrait s Z V)
    (b : Z.box amplitude) (v : V.box amplitude) (u : dial.Pick) :
    z.vf.Portrait s (Z.round u) (V.round u) := by
  have m := gust_cap.mono (gust_f z).le
  refine ⟨(dial_box (Z.round_on u)).fits m,(dial_box (V.round_on u)).fits m, fun t => ?_⟩
  rw [(box_dial b).cut_round,(box_dial v).cut_round]
  exact port.cut _

namespace Run
variable (r : Run p X Y Z R T)
include r

theorem round_gain (k : u.Minimizes (strike Z R)) :
    fuel (Z.round u) (R.round u) + jump ((bump Z).round u) (Z.round u)
      ≤ₐ[z.main.G.res mist.v] highCost z X := by
  have zbox : Z.box amplitude := r.response.box
  trop -triggers only [round_less k zbox r.response.boxH,r.fuel_le,bump_jump zbox]

theorem round_fuel (k : u.Minimizes (strike Z R)) :
    fuel (Z.round u) (R.round u) ≤ₐ[z.main.G.res mist.v] highCost z X := by
  trop -triggers only [r.round_gain k,jump_nonneg ((bump Z).round u) (Z.round u)]

variable [SQ.Passage] [SQ.Tight]

theorem round_jump (k : u.Minimizes (strike Z R)) :
    jump ((bump Z).round u) (Z.round u) ≤ z.main.G.res (Q 3100) := by
  have fixed := (round_clean r.response.clean r.response.box u).fixed
  xrtrop only [r.round_gain k,high_fuel fixed (R.round u),high_floor (dial_box (R.round_on u)),r.sleet.height]

end Run

end OAI.NumberTheory.RankCircuits.VF.Forge
