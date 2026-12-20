/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Route.Signal

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep

open Growth NSA Tally HX HX.Obj Square Square.Curve Meter
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck} {q : Sweep k I}

section
variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X : C.Obj}

/-- Normalized polarization price used at a star.
A and B are baselines; U and V ideal floors. -/
def priceTag (r : G.R) (A B U V : X.Flag) :=
  max 0 (((A.nd U)^2 + (B.nd V)^2 - (U.nd V)^2) / 2 - 2*r*A.nd₁ B)

@[legal] theorem legal_priceTag : Legal (@priceTag G _ C) := by unfold priceTag; legal

private theorem price_tag (r : G.R) (A B U V : X.Flag) :
    X.dim * priceTag r A B U V ≤
    max 0 (((A.d U)^2 + (B.d V)^2 - (U.d V)^2) / 2 - 2*r*(A.over B + B.over A)) := by
  unfold priceTag
  refine (mul_le_mul_of_nonneg_right X.dim_le_volumeUnit (le_max_left ..)).trans ?_
  have p := X.volumeUnit_pos
  rw [Flag.nd_sq,Flag.nd_sq,Flag.nd_sq,Flag.nd₁_eq,Flag.d₁,mul_max_of_nonneg _ _ p.le,mul_zero]
  apply le_of_eq
  congr 1
  field_simp

private theorem tail_sum (U V : X.Flag) :
    U.tail V 0 ^ 2 + V.tail U 0 ^ 2 = U.d V ^ 2 := by
  simpa only [Arena.Pt.shift_zero,neg_zero] using U.finePt.tail_sum V.finePt 0

variable {r : ℝˢ} (s : Span G (-r) r)

/-- Shift by r+clipped offset. -/
def across (U : X.Flag) (h) := U.shift (r + s.clip h) (s.hi.add (s.clip_mod h))

@[legal] theorem legal_across : Legal (@across G _ C X r s) := by unfold across; legal

private theorem strip (B V : X.Flag) :
    s.area (fun h => B.over (across s V h)) =
      (B.tail V 0 ^ 2 - B.tail V (-(G.res r+G.res r))^2)/2 := by
  have step (h) : B.over (across s V h) = B.owe V (-G.res r - s.clock h) := by
    rw [across, ← Flag.owe_zero, Flag.owe_def, Flag.finePt_shift,
      Arena.Pt.owe_shift_right, Scale.res_add s.hi (s.clip_mod h), zero_sub,
      neg_add, ← sub_eq_add_neg]
    rfl
  simp_rw [step]
  rw [s.strip, Scale.res_neg, sub_self, neg_add, ← sub_eq_add_neg]

private theorem directional
    (A B U V W Y F : X.Flag)
    (band : V ≤ B) (band' : B ≤ V.shift (r+r) (s.hi.add s.hi)) (order : F ≤ Y) :
    ((B.d V)^2 - (U.tail V 0)^2)/2 ≤
      s.area (fun h => pulse Y F (across s W h)) +
        2 * G.res r * (B.over A + A.over Y + F.over U + W.over V) := by
  have huge : B.tail V (-(G.res r + G.res r)) = 0 := by
    have i := Flag.finePt_mono band'
    rw [Flag.finePt_shift,Scale.res_add s.hi s.hi] at i
    have j := (Arena.Pt.shift_le_shift _ _ (-(G.res r+G.res r))).mpr i
    rw [Arena.Pt.shift_neg_shift] at j
    rw [Flag.tail_def,Arena.Pt.tail_eq,sup_eq_right.mpr j,Arena.Pt.d_self]
  have zero : B.tail V 0 = B.d V := by
    rw [Flag.tail_def,Arena.Pt.tail_eq,Arena.Pt.shift_zero,
      sup_eq_left.mpr (Flag.finePt_mono band)]
  calc
    _ ≤ s.area (fun h => B.over (across s V h)) - s.area (fun h => U.over (across s V h)) := by
      rw [strip,strip,zero,huge]
      linarith [sq_nonneg (U.tail V (-(G.res r + G.res r)))]
    _ ≤ _ := by
      rw [show 2 * G.res r = G.res r - G.res (-r) by rw [Scale.res_neg]; ring,← s.area_const]
      focus_sum
      intro h
      have e : (across s W h).over (across s V h) = W.over V := Flag.over_shift ..
      have t := pulse_triangle order (across s W h) (across s V h)
      unfold pulse at *
      linarith only [B.over_triangle A (across s V h),A.over_triangle Y (across s V h),
        F.over_triangle U (across s V h),t,e]

end

/-- Comparison bands. -/
structure Template (q : Sweep k I) (i : I) where
  base : (z.X (q.s i)).Flag
  foot : (z.X (q.s i)).Flag
  low : foot ≤ base
  high : base ≤ foot.shift (q.radius i + q.radius i)
    ((q.roll i).mod.add (q.roll i).mod)
  box_base : base.box q.A
  box_foot : foot.box q.A
  paid : k.PaidFlag (q.s i) base

namespace Run

variable [Soundness] (u : q.Run) (d : I → q.game.D)
variable {i j : I} (a : q.Template i) (b : q.Template j)
variable {X : z.H.Obj} (R : CutMap (z.X (q.s i)) X) (T : CutMap (z.X (q.s j)) X)

def starError :=
  (R.map a.base).over (R.map (u.reply i (d i))) +
    (R.map (u.floor i)).over (R.map a.foot)

theorem starError_nonneg : 0 ≤ u.starError d a R :=
  add_nonneg (Flag.over_nonneg ..) (Flag.over_nonneg ..)

/-- One direction. -/
private theorem tag_one :
    (((T.map b.base).d (T.map b.foot))^2 -
      ((R.map a.foot).tail (T.map b.foot) 0)^2)/2 ≤
    u.signal d R T + 2 * q.r j *
      ((T.map b.base).over (R.map a.base) + (u.starError d a R + u.starError d b T)) := by
  have label (h) : across (q.circle j) (T.map (u.floor j)) h = T.map (u.frame j h) := by
    rw [across,← T.map_shift,floor,Span.lower,Flag.shift_shift,frame]
    congr 2
    ring
  have low := T.map_mono b.low
  have hi := T.map_mono b.high
  rw [T.map_shift] at hi
  apply (directional (q.circle j) (R.map a.base) _ _ _ (T.map (u.floor j)) _ _ low hi
    (R.map_mono (u.floor_le i (d i)))).trans
  apply add_le_add
  · unfold signal
    focus_sum
    intro h
    rw [label]
    exact u.frame_le ..
  · apply mul_le_mul_of_nonneg_left _ (show 0 ≤ 2 * q.r j by xrtrop only [q.r_ok j])
    unfold starError
    linarith only [(T.map b.base).over_nonneg (T.map (u.reply j (d j)))]

theorem tag_le {r} (hi : q.r i ≤ r) (hj : q.r j ≤ r) :
    X.dim * priceTag r (R.map a.base) (T.map b.base) (R.map a.foot) (T.map b.foot) ≤
    u.signal d R T + u.signal d T R +
      2 * (q.r i + q.r j) * (u.starError d a R + u.starError d b T) := by
  apply (price_tag ..).trans
  apply max_le
  · exact add_nonneg (add_nonneg (u.signal_nonneg ..) (u.signal_nonneg ..))
      (mul_nonneg (by xrtrop only [q.r_ok i,q.r_ok j])
        (add_nonneg (u.starError_nonneg ..) (u.starError_nonneg ..)))
  · linarith only [u.tag_one d a b R T, u.tag_one d b a T R,
      tail_sum (R.map a.foot) (T.map b.foot),
      mul_le_mul_of_nonneg_right hi ((R.map a.base).over_nonneg (T.map b.base)),
      mul_le_mul_of_nonneg_right hj ((T.map b.base).over_nonneg (R.map a.base))]

end Run

end OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep
