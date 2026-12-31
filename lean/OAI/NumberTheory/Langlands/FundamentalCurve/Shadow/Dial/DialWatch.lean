module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Dial.DialSpeed
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.SpotTrace
import OAI.NumberTheory.Langlands.FundamentalCurve.Point.PointArrow

/-! # Normalized speed watches -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Dial

open ArithmeticIntersections Arith

@[implicit_reducible] private noncomputable def byFactor (D : Ac) [Abel D] [Measured D] {t : ℝ} (ht : 0 < t) :
    Measured D where
  len := {
    toFun X := len D X / t
    zero := by simp
    add h := by rw [(len D).add h,add_div]
    nonneg _ := div_nonneg ((len D).nonneg _) ht.le }
  faithful X h := len_faithful D X ((div_eq_zero_iff.mp h).resolve_right ht.ne')


variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

public class Normal (L : T.Level) : Prop where
  watch (p : L.Pt) (t) : ∃ w : Watch L.H, w.scale = 1 ∧ w.read = speed p t


variable [SlopeKit B.R] [Serre.Available.{0}]

private theorem compact (x : L.CompactPt) {t} (ht : 0 < t) :
    ∃ w : Watch L.H, w.scale = 1 ∧ w.read = speed x.pt t := by
  obtain ⟨w,sc,h⟩ := x.eval.exists_watch_trace ht.le
  let m := (L.horiz false).realize.toMap
  refine ⟨{ D := w.D
            measured := byFactor _ ht
            F := m.c.seq w.F
            scale := 1
            rightExact := m.exactC.rightExact.seq w.rightExact
            rank_bundle := ?_ },rfl,?_⟩
  · intro X _
    change len w.D (w.F (m.c X)) / t = _
    rw [w.rank_bundle,sc,mul_div_cancel_left₀ _ ht.ne',one_mul]
    exact ((B.R.rank_iso (m.fiber.app X)).trans (m.rank_eq _))
  · funext X
    change w.read (m.c X) / t = _
    rw [h,speed_compact _ ht]
    rfl


public theorem normal : Normal L where
  watch p t := by
    by_cases h : speed p t = p.toPoint.coord
    · rw [h]
      exact ⟨p.toPoint.rep.watch,rfl,p.toPoint.watch_read⟩
    have ht : 0 < t := not_le.mp (fun k => h (speed_neg _ k))
    have hp : IsCompact (MulAction.orbit L.Z p) :=
      by_contra fun k => h (congrFun (speed_far k) t)
    exact compact ⟨p,hp⟩ ht

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Dial
