module
public import OAI.NumberTheory.RankCircuits.Dynamo.ZoomTerm
public import OAI.NumberTheory.RankCircuits.Dynamo.Run

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo
open NSA Growth Tally Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

/-- Normal range for clocks including picker grids and moves. -/
@[trop_unfold] def horizon : ℝˢ := 20 * W^3

@[internal] def clipTime (t : ℝˢ) := min horizon (max (-horizon) t)

theorem clipTime_eq {t} (h : |t| ≤ horizon) : clipTime t = t := by unfold clipTime; trop
theorem clipTime_le (t) : |clipTime t| ≤ horizon := by unfold clipTime; trop

@[internal] def Centered := Band horizon

theorem Centered.warm {f} (c : Centered f) : Warm f := Band.mono c (by trop)

@[simp] theorem centered_one (r t) : Centered (.one r t) ↔ |t| ≤ horizon := band_one _ _ _ (by trop)
@[simp] theorem centered_pair (r t s u) :
    Centered (.pair r t s u) ↔ r ≠ s ∧ |t| ≤ horizon ∧ |u| ≤ horizon :=
  band_pair _ _ _ _ _ (by trop)

namespace Spec

structure Solo where
  t : ℝ
  v : Site

structure Duo where
  a : Solo
  b : Solo
  frac : ℝ

structure Cmd (k : Rack) where
  row : k.Row
  duo : Duo
  pulse : Bool

end Spec

/-- Primary label (clock, site). -/
abbrev Solo := Hy Spec.Solo

/-- Secondary label: chord between primaries. -/
abbrev Duo := Hy Spec.Duo

@[internal] def CmdObj : NSA.Obj := ★[k:=rack](Spec.Cmd k)

/-- Command: row plus secondary label. May also be a pulse command
(using first clock only). -/
abbrev Cmd := CmdObj.El

@[internal] def HistObj : NSA.Obj := ★[c:=CmdObj](List c)

/-- History of activation moves. Empty and snoc extend chronologically. -/
abbrev Hist := HistObj.El

namespace Solo
@[internal] def mk (t : ℝˢ) (v : Site) : Solo := ★(⟨t,v⟩)
@[internal] def last (t : ℝˢ) := mk t Zoom.final.terminal
@[internal] def time (x : Solo) := clipTime (★(x.t))
@[internal] def site (x : Solo) : Site := ★(x.v)

@[simp] theorem time_mk (t v) : (mk t v).time = clipTime t := by standardize; rfl
@[simp] theorem site_mk (t v) : (mk t v).site = v := by standardize; rfl
@[simp] theorem time_last (t) : (last t).time = clipTime t := time_mk ..
@[simp] theorem site_last (t) : (last t).site = Zoom.final.terminal := site_mk ..
theorem time_le (x : Solo) : |x.time| ≤ horizon := clipTime_le _
end Solo

namespace Duo
@[internal] def mk (a b : Solo) (t : ℝˢ) : Duo := ★(⟨a,b,t⟩)
@[internal] def a (y : Duo) : Solo := ★(y.a)
@[internal] def b (y : Duo) : Solo := ★(y.b)
@[internal] def ratio (y : Duo) : ℝˢ := min 1 (max 0 (★(y.frac)))

@[simp] theorem a_mk (x y t) : (mk x y t).a = x := by standardize; rfl
@[simp] theorem b_mk (x y t) : (mk x y t).b = y := by standardize; rfl

theorem ratio_mk (x y) {t} (h : 0 ≤ t) (g : t ≤ 1) : (mk x y t).ratio = t := by
  rw [show (mk x y t).ratio = min 1 (max 0 t) by standardize; rfl]
  trop

@[trop_trigger ratio] theorem ratio_bounds (y : Duo) : 0 ≤ y.ratio ∧ y.ratio ≤ 1 := by
  unfold ratio; trop
end Duo

@[internal] def Solo.duo (x : Solo) : Duo := .mk x x 0

namespace Cmd
variable (r : Row) (y : Duo) (t : ℝˢ)
@[internal] def chord : Cmd := ★(⟨r,y,false⟩)
@[internal] def single (x : Solo) : Cmd := chord r x.duo
@[internal] def tap (u : ℝˢ) : Cmd := single r (.last u)
@[internal] def pulse : Cmd := ★[x:=(Solo.last t).duo](⟨r,x,true⟩)

variable (c : Cmd)
@[internal] def row : Row := ★(c.row)
@[internal] def duo : Duo := ★(c.duo)
@[internal] def Pulse : Prop := ★(c.pulse = true)
@[internal] def time := c.duo.a.time

@[simp] theorem row_chord : (chord r y).row = r := by standardize; rfl
@[simp] theorem is_chord : ¬ (chord r y).Pulse := by standardize; simp
@[simp] theorem row_pulse : (pulse r t).row = r := by standardize; rfl
@[simp] theorem is_pulse : (pulse r t).Pulse := by standardize; simp

@[simp] theorem duo_chord : (chord r y).duo = y := by standardize; rfl
@[simp] theorem time_pulse : (pulse r t).time = clipTime t := by standardize; rfl

@[simp] theorem row_single (x) : (single r x).row = r := row_chord ..
@[simp] theorem is_single (x) : ¬ (single r x).Pulse := is_chord _ _
@[simp] theorem row_tap : (tap r t).row = r := row_single ..
@[simp] theorem is_tap : ¬ (tap r t).Pulse := is_single _ _
theorem time_le : |c.time| ≤ horizon := c.duo.a.time_le

end Cmd

abbrev histCap := QN 400

namespace Hist
@[internal] def empty : Hist := ★([])

variable (h : Hist)
@[internal] def snoc (c : Cmd) : Hist := ★(h ++ [c])
@[internal] def take (n : ℕˢ) : Hist := ★(h.take n)
@[internal] def Prefix (g : Hist) : Prop := ★(h <+: g)
@[internal] def len : ℕˢ := ★(h.length)
@[internal] def OK := h.len ≤ histCap
@[internal] def uses (r : Row) : Prop := ★(r ∈ h.map Spec.Cmd.row)
@[internal] def Fresh (r : Row) := ¬ h.uses r
@[internal] def retire : ℕˢ := ★(h.countP Spec.Cmd.pulse)
@[internal] def rows : IPred Row := ★(fun r => r ∈ h.map Spec.Cmd.row)
@[internal] def permit : Permit := .mk h.rows h.retire

end Hist
end OAI.NumberTheory.RankCircuits.Dynamo
