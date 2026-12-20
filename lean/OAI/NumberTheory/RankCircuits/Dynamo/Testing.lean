module
public import OAI.NumberTheory.RankCircuits.Dynamo.Listener
public import OAI.NumberTheory.RankCircuits.Dynamo.Resistance

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.Zoom
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

namespace Voice

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (v : Voice E V)


open Instrument Sync

/-- Calibration assumptions on a steady trajectory. -/
def Attentive : Prop :=
  v.Regular ∧ RetireOK v.perm.retire ∧ ∃ P f, v.D.Listener v.S P f

def live (t : ℝˢ) := v.D.loud v.perm.retire v.row t

def probe (t : ℝˢ) := v.D.touch v.perm.retire v.row t

/-- Energy drop/resolvent quotient. -/
def slope2 (t : ℝˢ) (X) := (v.live t X - v.live t (v.probe t X))/δ

def travel (t : ℝˢ) (X : V.Pt) := X.d (v.probe t X)/δ

theorem slope_eq (t X) :
    δ * v.slope2 t X = v.live t X - v.live t (v.probe t X) := by
  rw [slope2,mul_div_cancel₀ _ (by trop)]

theorem travel_eq (t X) :
    δ * v.travel t X = X.d (v.probe t X) := by
  rw [travel,mul_div_cancel₀ _ (by trop)]

theorem probe_gap (t X Y) :
    δ * v.live t (v.probe t X) + (v.probe t X).d X ^ 2/2 + (v.probe t X).d Y ^ 2/2 ≤
      δ * v.live t Y + Y.d X ^ 2/2 :=
  v.D.touch_gap ..


theorem travel_le (t X) : v.travel t X^2 ≤ v.slope2 t X := by
  have g := v.probe_gap t X X
  rw [Pt.d_self,Pt.d_comm] at g

  rw [← v.travel_eq] at g
  apply le_of_mul_le_mul_left _ (show 0 < δ^2 by trop)
  cash [v.slope_eq t X, show 0 < δ by trop]

/-- Fired and tame. -/
def Lit (t : ℝˢ) (X : V.Pt) : Prop :=
  (∃ c, v.D.Fired v.perm v.S (.burn (v.f t) c) X) ∧ v.loss t X ≼ₐ[uR] 1

variable {X : V.Pt} {t : ℝˢ} {c : 𝕜}

theorem a_mod (b : |t| ≤ horizon) : v.a t ≼ₐ[uR] 1 := by
  xrtrop [v.a_le b] unfold [uR]

theorem lit_curve (b : |t| ≤ horizon) : v.Lit t (v.curve t) :=
  ⟨⟨_,v.fired b⟩,v.a_mod b⟩

variable {v}

theorem Resists.lit (w : v.Resists t c X) : v.Lit t X :=
  ⟨w.fired, by trop only [w.price,v.a_mod (t:=t) (by trop [w.watch])]⟩

theorem Lit.rate (l : v.Lit t X) :
    v.D.rateAt v.row t X = (v.loss t X).val := by
  obtain ⟨_,g⟩ := l.1
  change _ = (v.D.fire (v.f t) X).val
  rw [v.D.fire_apply,v.physics.pen0 g,add_zero,f,v.D.rate_one]
  rfl


theorem Lit.rate_le (l : v.Lit t X) : v.D.rateAt v.row t X ≤ Q 150 := by
  rw [l.rate]; xrtrop only [l.2] unfold [uR]

theorem Lit.trail (l : v.Lit t X) : v.D.Trail v.perm v.S X :=
  let ⟨_,g⟩ := l.1
  g.output

section

variable {P : Sync.Play V} {g : Ramp.Profile}
variable (ok : RetireOK v.perm.retire) (h : v.D.Listener v.S P g)

include ok h

theorem Lit.toggle {s} (l : v.Lit t X) (b : |s| ≤ 1) :
    v.live t (P (Zoom.toggle v.perm.retire s) X) =ₐ[uR] cold (-s) * v.loss t X := by
  obtain ⟨_,q⟩ := l.1
  have m := h.hearing_toggle ok q l.rate_le b
  rw [l.rate] at m
  rw [live,cold,neg_neg]
  have a : |hexp s| ≤ 3 := by
    standardize with b
    cash [Real.abs_exp_sub_one_le b]
  xrtrop unfold [uR]

end

namespace Attentive

variable (p : v.Attentive) (l : v.Lit t X)
include p l

theorem match_live :
    v.live t X =ₐ[uR] v.loss t X := by
  obtain ⟨_,o,_,_,h⟩ := p
  obtain ⟨_,q⟩ := l.1
  have m := h.hearing o q l.rate_le
  rw [l.rate] at m
  unfold live uR
  rtrop


theorem drop :
    δ * v.slope2 t X ≤ₐ[uR] 3 * (v.loss t X - v.loss t (v.probe t X)) := by
  obtain ⟨_,o,_,_,h⟩ := p
  obtain ⟨_,q⟩ := l.1
  have pen : v.D.penalty (v.f t) (v.probe t X) = 0 :=
    le_antisymm ((h.drains _ _ _ _ _).trans_eq (v.physics.pen0 q)) (Loss.nonneg ..)
  have eq : v.D.rateAt v.row t (v.probe t X) = (v.loss t (v.probe t X)).val := by
    change _ = (v.D.fire (v.f t) _).val
    rw [v.D.fire_apply,pen,add_zero,f,v.D.rate_one]
    rfl
  rw [v.slope_eq]
  unfold probe at eq ⊢
  have m := h.sharp o q l.rate_le
  rw [l.rate,eq] at m
  unfold live uR
  rtrop

end Attentive
end Voice
end OAI.NumberTheory.RankCircuits.Dynamo.Zoom
