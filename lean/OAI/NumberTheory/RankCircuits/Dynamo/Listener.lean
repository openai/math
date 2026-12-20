/- Changed for OAI.NumberTheory.EllipticRank: sparse legality port. -/
module
public import OAI.NumberTheory.RankCircuits.Dynamo.ShortExp
public import OAI.NumberTheory.RankCircuits.Dynamo.ToStrike
public import OAI.NumberTheory.RankCircuits.Dynamo.ToggleCross
public import OAI.NumberTheory.RankCircuits.Carillon.Ring

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (D : Instrument E V)

open Sync Zoom

/-- Listener assumptions for calibration: marker laws, sharp drop,
and mutuality for touch probes. -/
structure Listener (S : V.Pt) (P : Sync.Play V) (f : Ramp.Profile) : Prop where
  bell : D.Carillon S P f
  tone : D.ClearTone S
  strike : D.ToStrike S P
  drains (k r t X) : D.Drains X (D.touch k r t X)

/-- Cost in the wick direction, including the hedge. -/
def loud (k : ℕˢ) (r : Row) (t : ℝˢ) := D.peal r t (lash k)

omit [A.BoxCompact] in
theorem loud_pitch (k r t X) (m : D.rateAt r t X ≤ Q 600) :
    (D.loud k r t X).val =ₐ[scoreBudget] D.pitchAt r t (lash k) X := by
  simp only [loud,peal,Loss.add_apply,Loss.smul_apply,pitchAt]
  unfold rateAt at m
  xrtrop

theorem touch_gap (k r t X Y) :
    δ * D.loud k r t (D.touch k r t X) + (D.touch k r t X).d X ^ 2/2 +
      (D.touch k r t X).d Y ^ 2/2 ≤ δ * D.loud k r t Y + Y.d X ^ 2/2 := by
  simpa only [touch,knock,loud,fid_diag,Loss.smul_apply,max_eq_left (show 0 ≤ δ by trop)] using!
    (δ • D.peal r t (lash k)).gap .unary (fun _ => X) Y


theorem cold_add_mod {a b : ℝˢ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    cold (a+b) = cold a * cold b := by
  have x := shortExp (x := -a) (by rwa [abs_neg])
  have y := shortExp (x := -b) (by rwa [abs_neg])
  unfold cold
  rw [show hexp (-(a+b)) = hexp (-a)*hexp (-b) from by standardize; rw [← Real.exp_add]; ring_nf]
  exact Scale.res_mul (by trop) (by trop)

omit [A.BoxCompact] in
open MatTrop in
theorem loud_shift (k r) {s t} (b : |t| ≤ horizon) (d : |t-s| ≤ 1) (X) (tim : D.Timed r s X) :
    D.loud k r t X =ₐ[ρ U] cold (t-s) * D.loud k r s X := by
  simp only [loud,peal,Loss.add_apply,Loss.smul_apply,cold,neg_sub]
  have m := shortExp (x:=s-t) (by cash)
  xrtrop [tim.heat (by trop) m,tim.pitch (x:=lash k) (by unfold lash; trop) (by trop) m]


namespace Listener

open MatTrop

variable {D} {S : V.Pt} {P : Sync.Play V} {f : Ramp.Profile}
variable (h : D.Listener S P f)
variable {p : Permit} {c t : ℝˢ} {r : Row} {X : V.Pt}
variable (ok : RetireOK p.retire)
variable (fire : D.Fired p S (.burn (.one r t) c) X)
variable (m : D.rateAt r t X ≤ Q 150)

include h ok fire

private theorem clear :
    D.pitchAt r t (lash p.retire) X =ₐ[scoreBudget] D.rateAt r t X := by
  have g := h.tone ok fire (show (Fuel.one r t).Has r t by simp)
    (hsingle (wick p.retire) 1)
    (by
      intro i hi
      have ne : i ≠ wick p.retire := by rintro rfl; exact hi ok.wick_mem
      standardize with ne; simp [ne]) (by trop)
  rw [pad_single,hvnorm_hsingle,abs_one,one_pow,one_mul] at g
  exact g

include m

theorem hearing :
    (D.loud p.retire r t X).val =ₐ[scoreBudget] D.rateAt r t X :=
  (D.loud_pitch _ r t X (by trop)).trans (h.clear ok fire)

theorem hearing_toggle {s} (b : |s| ≤ 1) :
    (D.loud p.retire r t (P (toggle p.retire s) X)).val
      =ₐ[scoreBudget] hexp s * D.rateAt r t X := by
  have e := h.bell.evenTone ok fire (r:=r) (t:=t) (by simp)
  have g := toggle_realizes ok b

  have d := e.damage_dil g ((twofold_score ok (by trop)).mono (by trop))
  apply (D.loud_pitch _ _ _ _ (by xtrop [d.rise])).trans
  have u := (e.after g).coax (markCol (wick p.retire))
  rw [hook_dil,twofold_wick ok] at u
  change D.pitchAt r t (lash p.retire) _ =ₐ[gS.v]
    D.pitchAt r t (_ • lash p.retire) _ at u
  have a : |hexp (s/2)| ≤ 3 := by
    standardize with b
    cash [Real.abs_exp_sub_one_le (x:=s/2) (by cash)]
  have z := e.tune.scale (x:=lash p.retire) (by unfold lash; trop)
    (a:=hexp (s/2)) (by trop)
  rw [show hexp s = hexp (s/2)^2 from by standardize; push_cast; rw [sq,← Real.exp_add,add_halves]]
  xtrop [h.clear ok fire]

theorem sharp :
    (D.loud p.retire r t X).val - (D.loud p.retire r t (D.touch p.retire r t X)).val
      ≤ₐ[Q 120] 3 * (D.rateAt r t X - D.rateAt r t (D.touch p.retire r t X)) := by
  have g := h.strike ok fire (h.bell.steady fire.output) m
  dsimp only at g
  have u := (h.drains p.retire r t X).rate r t
  trop [D.loud_pitch p.retire r t X (by trop),
    D.loud_pitch p.retire r t (D.touch p.retire r t X) (by trop)]

end Listener
end OAI.NumberTheory.RankCircuits.Harp.Instrument
