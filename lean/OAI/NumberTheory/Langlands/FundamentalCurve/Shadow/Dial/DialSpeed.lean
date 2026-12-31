module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Dial.DialRate
public import OAI.NumberTheory.Langlands.FundamentalCurve.OrbitsCompactAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.PointBasic

/-!
# Normalized point speeds

Normalized rates at all points-frames of a level. On strictly
positive times, an evaluation trace per duration on compact places;
on all durations on wandering points, tangent rate.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Dial

open ArithmeticIntersections Arith TimeGroup

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

open Classical in
def speed (p : L.Pt) (t : ℝ) (X : L.H.C) : ℝ :=
  if 0 < t then
    if h : IsCompact (MulAction.orbit L.Z p) then
      (Tower.Level.CompactPt.mk p h).trace X t / t
    else p X
  else p X

theorem speed_neg (p : L.Pt) {t} (ht : t ≤ 0) :
    speed p t = p.toPoint.coord :=
  funext fun _ => ite_eq_right ht.not_gt

theorem speed_far {p : L.Pt} (hp : ¬ IsCompact (MulAction.orbit L.Z p)) :
    speed p = fun _ => p.toPoint.coord := by
  funext t X
  simp [speed,hp]

theorem speed_compact (x : L.CompactPt) {t} (ht : 0 < t) (X) :
    speed x.pt t X = x.trace X t / t := by
  rw [speed,ite_eq_left ht,dite_eq_left x.compact]

variable [L.CompactLaws]

theorem speed_rate (x : L.CompactPt) {v} {e : (B.compact v).Eval}
    (he : L.tangent e = x.point) (t) (X) :
    rate e t ((L.horiz false).realize.c X) = speed x.pt t X := by
  rcases lt_or_ge 0 t with h|h
  · have hx : x = L.compactPt v e :=
      x.point_injective (by rw [L.point_compactPt,he])
    rw [rate, ite_eq_left h, speed_compact _ h,hx,L.trace_compactPt]
  · rw [speed_neg _ h,rate,ite_eq_right h.not_gt]
    exact congrArg (fun y : Point L.H => y X) he

theorem tangent_eval (x : L.CompactPt) : L.tangent x.eval = x.point := by
  rw [← L.point_compactPt,x.compactPt_eval]

theorem speed_continuous_compact (t) (X : L.H.C) :
    Continuous (fun x : L.CompactPt => speed x.pt t X) := by
  rcases lt_or_ge 0 t with h|h
  · simp only [speed_compact _ h]
    exact ((L.continuous_trace X).comp (continuous_id.prodMk continuous_const)).div_const _
  · simp only [speed_neg _ h]
    exact (Point.continuous_apply X).comp Tower.Level.CompactPt.continuous_point


theorem speed_translate (acts : L.D.ActsPoint) (p : L.Pt) (z : L.Z) (t) (X) :
    speed p (scale z * t) ((L.D.translate false z).c X) = speed (z • p) t X := by
  rcases le_or_gt t 0 with h|h
  · rw [speed_neg _ h, speed_neg _ (mul_nonpos_of_nonneg_of_nonpos (scale_pos z).le h)]
    exact (acts.smul_apply ..).symm
  by_cases k : IsCompact (MulAction.orbit L.Z p)
  · obtain ⟨x,rfl⟩ : ∃ x : L.CompactPt, x.pt = p := ⟨⟨p,k⟩,rfl⟩
    rw [← x.pt_smul,speed_compact _ h,speed_compact _ (mul_pos (scale_pos z) h),
      x.trace_translate,mul_div_mul_left _ _ (scale_ne_zero z)]
  · rw [speed_far k,speed_far (by rw [MulAction.orbit_smul]; exact k)]
    exact (acts.smul_apply ..).symm


theorem coherent_speed [SlopeKit B.R] (p : L.Pt) : coherent (speed p) := by
  intro t X Y i
  by_cases h : IsCompact (MulAction.orbit L.Z p)
  · obtain ⟨x,rfl⟩ : ∃ x : L.CompactPt, x.pt = p := ⟨⟨p,h⟩,rfl⟩
    rw [← speed_rate x (tangent_eval x),← speed_rate x (tangent_eval x)]
    exact coherent_rate _ _ ((L.horiz false).realize.c.iso i)
  · rw [speed_far h]
    exact p.toPoint.iso i

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Dial
