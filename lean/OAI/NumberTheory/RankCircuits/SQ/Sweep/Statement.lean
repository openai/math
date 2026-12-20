/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Sweep.Balance

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep.Run

open Growth NSA Tally HX HX.Obj Square Square.Curve Meter
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck} {q : Sweep k I}
variable [Soundness]

variable (u : q.Run)

abbrev target (i) := u.x.T i

def floor (i) := (q.circle i).lower (u.target i)
def ceiling (i) := (q.circle i).upper (u.target i)
def reply (i d) := (q.circle i).clamp (u.target i) (u.answer i d)

/-- Ordinary (vertical) swing. -/
def vertical (i d) :=
  (q.circle i).swing (u.target i) (u.answer i d)

/-- The slot expense: change in the cost (negative degree)
from target to clamped reply. -/
def expense (i d) :=
  (k.body (q.s i) 0).dg (u.target i) -
  (k.body (q.s i) 0).dg (u.reply i d)

/-- Expense, less vertical allowance. -/
def debit (i d) :=
  u.expense i d - q.H * q.μ i * (u.vertical i d + q.r i)

def high (t) := u.x.high (u.time t)
def low (t) := u.x.low (u.time t)
def slip (t) := q.game.receipt (u.old t) (u.new t) (u.high t) (u.low t)
  (q.tilt (u.time t)) (u.Z.cut t)
def chip (t) := q.game.reward (u.old t) (u.new t) (u.high t) (u.low t) (u.Z.cut t)

def statement (i d) := q.field.area (fun t => u.slip t i d)
def tip (i d) := q.field.area (fun t => u.chip t i d)

@[legal] theorem legal_target : Legal (target (q := q)) := by unfold target; legal
@[legal] theorem legal_floor : Legal (floor (q := q)) := by unfold floor; legal
@[legal] theorem legal_ceiling : Legal (ceiling (q := q)) := by unfold ceiling; legal
@[legal] theorem legal_reply : Legal (reply (q := q)) := by unfold reply; legal
@[legal] theorem legal_vertical : Legal (vertical (q := q)) := by unfold vertical; legal
@[legal] theorem legal_expense : Legal (expense (q := q)) := by unfold expense; legal
@[legal] theorem legal_debit : Legal (debit (q := q)) := by unfold debit; legal
@[legal] theorem legal_high : Legal (high (q := q)) := by unfold high; legal
@[legal] theorem legal_low : Legal (low (q := q)) := by unfold low; legal
@[legal] theorem legal_slip : Legal (slip (q := q)) := by unfold slip; legal
@[legal] theorem legal_chip : Legal (chip (q := q)) := by unfold chip; legal
@[legal] theorem legal_statement : Legal (statement (q := q)) := by unfold statement; legal
@[legal] theorem legal_tip : Legal (tip (q := q)) := by unfold tip; legal

theorem target_box (i) : (u.target i).box (q.wall i) :=
  (q.face i).box (u.x.target i)

theorem floor_box (i) : (u.floor i).box q.A :=
  ((u.target_box i).shift _ (q.circle i).lo).mono (by cash only [q.cover i,q.radius_ok i |>.1])

theorem reply_nudged (i d) : (u.reply i d).Nudged (u.target i) (q.radius i) :=
  (q.circle i).nudged ..

theorem reply_box (i d) : (u.reply i d).box q.A :=
  ((u.reply_nudged i d).box (u.target_box i)).mono (by cash only [q.cover i])

theorem floor_le (i d) : u.floor i ≤ u.reply i d :=
  (q.circle i).under _ _

theorem ceiling_ge (i d) : u.reply i d ≤ u.ceiling i :=
  (q.circle i).over_clamp _ _

theorem vert_bound (i d) : |u.vertical i d| ≤ q.r i :=
  (q.circle i).swing_bound ..

theorem swing_eq (i d) :
    (u.reply i d).tr - (u.floor i).tr =
      q.μ i * (u.vertical i d + q.r i) := by
  have eq : u.vertical i d = (u.reply i d).ntr - (u.target i).ntr := rfl
  have w := k.weftOK (q.good_f i)
  have m : q.μ i = (z.X (q.s i)).volumeUnit := (k.unit_slot (q.good_f i)).symm
  rw [eq,Flag.ntr_eq,Flag.ntr_eq,floor,Span.lower,Flag.tr_shift,Scale.res_neg,m,r,← w.unit_X]
  field_simp [(z.X (q.s i)).volumeUnit_pos.ne']
  ring

theorem high_cut (t i) : (u.high t i).1 = (u.ceiling i).cut t := by
  rw [ceiling,Span.upper,Flag.cut_shift]
  exact ((q.face i).equal (u.x.target i)
    ((u.together t).shift (q.radius_mark i))).symm

theorem low_cut (t i) : (u.low t i).1 = (u.floor i).cut t := by
  change (u.target i).cut (u.time t + q.radius i) = _
  rw [← sub_neg_eq_add,floor,Span.lower,Flag.cut_shift]
  exact ((q.face i).equal (u.x.target i)
    ((u.together t).shift (q.radius_mark i).neg)).symm

theorem slip_bound (t i d) :
    let a := q.H + 2 * q.κ * z.G.res q.A
    let C := (u.reply i d).cut t
    let L := (u.floor i).cut t
    let b := k.body (q.s i) 0
    b.d L - b.d C - a * (C.dim - L.dim) + u.chip t i d ≤ u.slip t i d := by
  intro a C L b
  rw [slip,Game.receipt,u.low_cut,u.high_cut]
  change _ ≤ b.d L + q.tilt (u.time t) * L.dim -
    (b.d C + q.tilt (u.time t) * C.dim) + u.chip t i d
  have le : L.dim ≤ C.dim := Sub.dim_mono (u.floor_le i d t)
  have e : q.tilt (u.time t) ≤ a := by unfold a; cash only [q.tilt_width (u.time t)]
  cash only [mul_le_mul_of_nonneg_right e (sub_nonneg.mpr le)]

theorem statement_bound (i d) :
    u.debit i d + u.tip i d ≤ u.statement i d +
      q.r i * (k.body (q.s i) 0).vol + 4 * q.κ * z.G.res q.A * q.μ i * q.r i := by
  let L := u.floor i
  let C := u.reply i d
  let b := k.body (q.s i) 0
  have l : L.box _ := u.floor_box i
  have c : C.box _ := u.reply_box i d
  have h :
      b.dg L - b.dg C - (q.H + 2 * q.κ * z.G.res q.A) * (C.tr - L.tr) + u.tip i d
        ≤ u.statement i d := by
    rw [← sub_sub_sub_cancel_right (b.dg L) (b.dg C) (z.G.res (-q.A) * b.vol),
        b.dg_window l q.field.le _ q.field.lo q.field.hi,
        b.dg_window c q.field.le _ q.field.lo q.field.hi,
        ← sub_sub_sub_cancel_right C.tr L.tr (z.G.res (-q.A) * (z.X (q.s i)).dim),
        ← q.field.trace c,← q.field.trace l]
    unfold tip statement lineInt
    focus_sum
    exact fun t => u.slip_bound t i d
  unfold L C b at h
  rw [u.swing_eq,floor,Span.lower,Bundle.dg_shift,Scale.res_neg] at h
  have l : 0 ≤ 2 * q.κ * z.G.res q.A * q.μ i := by
    xrtrop only [q.κ_ok,q.span_ok,q.μ_ok i]
  have m := mul_le_mul_of_nonneg_left (abs_le.mp (u.vert_bound i d)).2 l
  unfold debit expense
  unfold r at h m ⊢
  linear_combination h + m

end OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep.Run
