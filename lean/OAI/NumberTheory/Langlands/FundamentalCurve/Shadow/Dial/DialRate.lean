module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Dial.DialReads
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpotAPI
public import OAI.NumberTheory.Langlands.PointEval
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.PointBasic

/-!
# Depth readings at ambient evaluation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Dial
open ArithmeticIntersections Arith
variable {R : Arith} {v : Place R} (e : v.Eval)

def rate (t : ℝ) (X : R.C) : ℝ :=
  if 0 < t then e.trace X t / t else e.point X

theorem rate_zero : rate e 0 = e.point.coord :=
  funext fun _ => ite_eq_right (lt_irrefl 0)

variable [SlopeKit R]

theorem coherent_rate : coherent (rate e) := by
  intro t X Y i
  simp only [rate, TraceKit.trace_iso e i, e.point.iso i]

theorem rate_cost (X) {t} (ht : 0 ≤ t) :
    t * rate e t X = e.trace X t := by
  rcases ht.eq_or_lt with rfl|h
  · rw [zero_mul,TraceKit.trace_of_nonpos _ _ le_rfl]
  · rw [rate, ite_eq_left h,mul_div_cancel₀ _ h.ne']

theorem done_plateau (X) (t) :
    e.Done X t ↔ ∀ s, t ≤ s → e.trace X s = e.trace X t := by
  constructor
  · intro h s st
    exact le_antisymm ((ENNReal.ofReal_le_ofReal_iff (e.trace_nonneg _ _)).mp
      ((e.trace_le_loss _ _).trans h)) (e.trace_mono X st)
  · exact fun h => iSup_le fun s => ENNReal.ofReal_le_ofReal (by
      rcases le_total t s with l|l
      · exact (h _ l).le
      · exact e.trace_mono X l)

theorem done_flat (X) {t} (ht : 0 ≤ t) :
    e.Done X t ↔ Flat (fun s => rate e s X) t := by
  rw [done_plateau]
  exact forall_congr' fun _ => imp_congr_right fun h => by
    rw [rate_cost _ _ ht,rate_cost _ _ (ht.trans h)]

variable [EvalPointKit R] [R.Spot]

theorem reads_rate {A B : R.Bundle} {f} (hf : A.Rat B f) :
    Reads (rate e) A B f (e.q A B f) (e.depth A B f) where
  rank t := by
    simp only [Place.Eval.q, Place.Eval.reducedRank, Bundle.obsRank, rate,e.point_apply]
    split <;> simp [sub_div]
  prof := {
    nonneg := by
      have h := e.spot.pole hf (le_refl 0)
      rw [EReal.coe_zero,neg_zero, SlopeKit.done_iff] at h
      rw [h, Bundle.obsDefect, rate_zero, e.point_apply]
    pole ht := (e.spot.pole hf ht).trans (done_flat e _ ht)
    pos ht hd := (e.spot.q_eq_zero (e.spot.strict_iff.mpr hd) ht).symm }

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Dial
