module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch.LatchBill
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch.LatchScale
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Dial.DialWatch
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber

/-!
# Reflecting parcels via readings
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch
open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}

open Dial Tower.Level

variable {L : T.Level} [Normal L]

theorem speed_bundle (p : L.Pt) (t) (V : L.H.Bundle) : speed p t V.obj = V.rank := by
  obtain ⟨w,one,e⟩ := Normal.watch p t
  rw [← e, Watch.read,w.rank_bundle,one,one_mul,V.rank_eq_rk]

variable [SlopeKit B.R] [L.CompactLaws]

theorem speed_valid (p : L.Pt) (t) : Valid (speed p t) := by
  rcases le_or_gt t 0 with ht|ht
  · rw [speed_neg p ht]
    exact valid _
  by_cases k : ¬ IsCompact (MulAction.orbit L.Z p)
  · rw [speed_far k]
    exact valid _
  obtain ⟨x,rfl⟩ : ∃ x : L.CompactPt, x.pt = p := ⟨⟨p,not_not.mp k⟩,rfl⟩
  obtain ⟨w,_,e⟩ := Normal.watch x.pt t
  refine ⟨?_, ⟨_,e⟩, ?_⟩
  · intro U V f h
    refine ⟨h.rat,?_⟩
    have z : x.point _ = 0 := (h.strictAt x.point).eq
    rw [Bundle.obsDefect]
    apply (low_speed x ht (by rw [x.slope_zero,z])).mp
    exact fun _ ht' _ => flat_zero x z ht'
  · intro X Y _
    let V := Bundle.of Y
    have h : x.trace (X ⊗ₒ Y) t = L.H.rk Y * x.trace X t :=
      calc
        _ = x.eval.trace ((i L).c X ⊗ₒ (i L).c Y) t :=
          x.eval.trace_iso ((i L).cT.mul X Y).symm t
        _ = _ := by
          rw [x.eval.trace_iso (tBraid ..)]
          exact (x.eval.trace_tensor_bundle ((i L).bundle V) _ _).trans
            (congrArg (· * _) (((i L).rank_eq V.gen).trans V.rank_eq_rk))
    rw [speed_compact x ht,speed_compact x ht,h,mul_div_assoc,mul_comm]


theorem Band.mirror {m} {D E} {a b : L.CompactPt → ℝ} (d : Band L m D a b)
    (alike : ∀ c, Valid c → c E = c D) : Band L m E a b := by
  have eq (x : L.CompactPt) := same_slope x (fun t => alike _ (speed_valid x.pt t))
  exact ⟨fun x _ ht h => (eq x _).trans (d.lower x ht h),
         fun x _ ht h => (eq x _).trans (d.upper x ht h),
         fun p k => (alike _ (valid _)).trans (d.wander p k)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch

