/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Route.Signal
public import OAI.NumberTheory.RankCircuits.SQ.Meter.Junction

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep

open Growth NSA Tally HX HX.Obj Square Square.Curve Meter
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck} (q : Sweep k I)


/-- Full radius for the card. -/
def Whole (i) := q.stop + q.wall i ≤ q.radius i

/-- Full radius and taller than partner i. -/
def Tall (i j) :=
  q.Whole j ∧ q.wall i + q.radius i + q.wall j ≤ q.radius j

/-- Tape size in residue. -/
def A₀ := z.G.res q.A

theorem A₀_ok : UnitOf k q.A₀ q.A := by unfold A₀; xrtrop only [q.span_ok]

theorem wall_le (i) : q.wall i ≤ q.A := by
  cash only [(q.radius_ok i).1,q.cover i]

theorem r_le (i) : q.r i ≤ q.A₀ := by
  xrtrop only [q.r_ok i,q.A₀_ok,
    show q.radius i ≤ q.A by cash only [q.cover i,(q.wall_ok i).1]]

namespace Run

variable [Soundness]

variable {q} (u : q.Run)

theorem answer_inside (i d) : (u.answer i d).box q.A :=
  (u.answer_box i d).mono (by cash only [q.room])

theorem reply_eq {i} (h : q.Whole i) (d) : u.reply i d = u.answer i d :=
  Span.clamp_of _ (Span.nudged_of_box (u.answer_box ..) (u.target_box i) h)

theorem reply_wide (i d) : (u.reply i d).box (q.wall i + q.radius i) :=
  (u.reply_nudged i d).box (u.target_box i)

theorem floor_wide (i) : (u.floor i).box (q.wall i + q.radius i) :=
  ((u.target_box i).shift _ (q.circle i).lo).mono (by cash only [(q.radius_ok i).1])

variable {i j : I} {X : z.H.Obj} (R : CutMap (z.X (q.s i)) X) (S : CutMap (z.X (q.s j)) X)
variable (t : q.Tall i j)
include t

/-- Anchor floor never hides probe. -/
theorem floor_probe (d h) : S.map (u.floor j) ≤ R.map (u.probe i d h) := by
  have a : (S.map (u.floor j)).Within (-q.wall j + -q.radius j) (q.wall j + -q.radius j) :=
    (Flag.Within.shift (u.target_box j) _ (q.circle j).lo).map S
  have b : (R.map (u.probe i d h)).box (q.radius j - q.wall j) :=
    (((u.answer_box i d).mono (by unfold Tall Whole at t; cash only [t.1])).inf
      ((u.frame_box i h).mono (by cash only [t.2]))).map R
  intro x
  rcases le_or_gt x (q.wall j + -q.radius j) with e|e
  · rw [b.low (by cash only [e])]; exact le_top
  · rw [a.high e]; exact bot_le

omit t [Soundness] in
private theorem now {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X : C.Obj} (F Y : X.Flag) (h : ℝˢ) (m : G.Mod h) :
    F.nowe Y (-G.res h) = F.over (Y.shift h m) / X.volumeUnit := by
  rw [Flag.nowe_eq, ← Flag.owe_zero]
  unfold Flag.owe
  rw [Flag.finePt_shift,Arena.Pt.owe_shift_right,zero_sub]

variable (d : I → q.game.D)

/-- Return pointwise. -/
theorem backward (h) :
    (S.map (u.answer j (d j))).ntr - (R.map (u.probe i (d i) h)).ntr ≤
      u.ping d S R h / X.volumeUnit := by
  rw [ping,pulse,Flag.over_of_le (u.floor_probe R S t (d i) h),sub_zero,u.reply_eq t.1,
      Flag.ntr_eq,Flag.ntr_eq,← sub_div]
  exact div_le_div_of_nonneg_right (Flag.tr_sub_le_over ..) X.volumeUnit_pos.le

omit t in
theorem bStrip :
    (q.circle i).area (fun h => (u.answer i (d i)).ntr - (u.probe i (d i) h).ntr) =
      (u.reply i (d i)).nd (u.target i) ^ 2 / 2 +
      q.r i * (u.answer i (d i)).nd₁ (u.reply i (d i)) +
      q.r i * ((u.answer i (d i)).ntr - (u.target i).ntr) + q.r i ^ 2 / 2 := by
  have e := (q.circle i).huber_strip (u.answer i (d i)) (u.target i)
  rw [(q.circle i).huber_clamp, mass_unitView, ← (k.weftOK (q.good_f i)).unit_X,
      div_self (z.X (q.s i)).volumeUnit_pos.ne',mul_one] at e
  refine Eq.trans ?_ e
  congr 1; funext h
  rw [Span.clock, now (u.answer i (d i)) (u.target i) _ ((q.circle i).clip_mod h),
      Flag.over_eq',Flag.ntr_eq,Flag.ntr_eq, ← sub_div]
  rfl

variable (one : X.unitView.mass = 1)
include one

private theorem forward_strip (F : X.Flag) (b : F.box (q.wall i + q.radius i)) :
    (q.circle j).area (fun h =>
      F.over (S.map (u.frame j h)) / X.volumeUnit) =
      F.nd (S.map (u.target j)) ^ 2 / 2 +
      q.r j * (F.ntr - (S.map (u.target j)).ntr) + q.r j ^ 2 / 2 := by
  have e := (q.circle j).huber_strip F (S.map (u.target j))
  have m : z.G.Mod (q.wall i + q.radius i) := by xtrop only [q.wall_ok i,q.radius_ok i]
  have n : z.G.Mod (q.wall j) := by xtrop only [q.wall_ok j]
  have l : z.G.res (q.wall i + q.radius i) + z.G.res (q.wall j) ≤ z.G.res (q.radius j) := by
    xrtrop only [m,n,q.radius_ok j,t.2]
  rw [huber_eq b ((u.target_box j).map S) m n l,one,mul_one] at e
  refine Eq.trans ?_ e
  congr 1; funext h
  rw [frame,CutMap.map_shift,Span.clock, now _ _ _ ((q.circle j).clip_mod h)]

omit t in
/-- Polarization at star. -/
def pendulum :=
  ((R.map (u.reply i (d i))).nd (S.map (u.target j)) ^ 2 -
   (R.map (u.target i)).nd (S.map (u.target j)) ^ 2) / 2


/-- Forward direction, exact. -/
theorem forward :
    u.pendulum R S d +
      q.r i * ((R.map (u.target i)).ntr - (S.map (u.target j)).ntr) - q.r i ^ 2 / 2 +
      q.r j * ((R.map (u.reply i (d i))).ntr - (R.map (u.target i)).ntr + q.r i) ≤
    u.signal d R S / X.volumeUnit := by
  have eq := congrArg₂ (· - ·)
    (u.forward_strip S t one _ ((u.reply_wide i (d i)).map R))
    (u.forward_strip S t one _ ((u.floor_wide i).map R))
  apply le_trans _ (le_trans (le_of_eq eq.symm) _)
  · unfold pendulum Flag.nd Flag.ntr
    rw [floor,Span.lower,CutMap.map_shift,Flag.unitPt_shift,Arena.Pt.tr_shift,Arena.Pt.d_shift_sq,
      one,z.G.res_neg,← r]
    apply le_of_eq; ring
  · rw [signal]
    focus_sum
    intro h
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (u.frame_le d R S h) X.volumeUnit_pos.le
end Run

end OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep
