module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch.LatchToll
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TotalOn
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion

/-!
# Evaluation bands imply subquotient bounds
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch
open ArithmeticIntersections Arith _root_.MeasureTheory

variable {R : Arith} [SlopeKit R]

public structure Edge (D : R.C) (m : ℝ) {v : R.Place} (e : v.Eval)
    (s t : ℝ) : Prop where
  left : 0 ≤ s
  right : 0 ≤ t
  taut : e.trace D s = m * s
  flat : e.Done D t

variable {D : R.C} {m : ℝ} {v : R.Place}
variable (E : Sb D) {W : R.Bundle}

private theorem pointwise {e : v.Eval} {s t : ℝ} (d : Edge D m e s t)
    (w : FromOn W E.quot) (fin : e.loss E.obj ≠ ⊤) :
    s * (m - W.rank) ≤ (e.loss E.obj).toReal ∧
    (e.loss E.quot).toReal ≤ t * W.rank := by
  obtain ⟨q,hq⟩ := w
  have le {r} (hr : 0 ≤ r) : e.trace E.quot r ≤ W.rank * r :=
    (e.trace_le_of_epic hq _).trans_eq (by rw [e.trace_bundle,max_eq_left hr])
  constructor
  · have low := e.trace_short E.short s
    rw [d.taut] at low
    have bound := (ENNReal.ofReal_le_iff_le_toReal fin).mp (e.trace_le_loss E.obj s)
    linarith [le d.left]
  · have done : e.Done E.quot t := (e.done_iff ..).mpr
      (le_antisymm ((e.slope_le_of_epic E.proj_epic _).trans_eq ((e.done_iff ..).mp d.flat))
        (e.slope_nonneg ..))
    rw [done.loss, ENNReal.toReal_ofReal (e.trace_nonneg ..),mul_comm]
    exact le d.right


variable [TotalOnKit R] [IsTorsion D]

private theorem average (unit : v.weight = 1) {f g : v.Eval → ℝ}
    (cf : Continuous f) (cg : Continuous g)
    (d : ∀ e, Edge D m e (f e) (g e))
    (w : FromOn W E.quot) :
    (∫ e, f e ∂v.law) * (m - W.rank) ≤ v.total E.obj ∧
    v.total E.quot ≤ (∫ e, g e ∂v.law) * W.rank := by
  have l := (v.loss_lt_top_ae E.obj).mono (fun e he => pointwise E (d e) w he.ne)
  simp only [← v.totalOn_univ,Place.totalOn,setIntegral_univ,unit,one_mul,← integral_mul_const]
  constructor
  · exact integral_mono_ae ((cf.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).mul_const _) (v.integrable_loss E.obj)
        (l.mono (fun _ h => h.1))
  · exact integral_mono_ae (v.integrable_loss E.quot) ((cg.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).mul_const _) (l.mono (fun _ h => h.2))


public theorem charge {ι : Type} {v : ι → R.Place}
    (cop : Pairwise (fun i j => (v i).Coprime (v j))) (unit : ∀ i, (v i).weight = 1)
    {f g : ∀ i, (v i).Eval → ℝ}
    (cf : ∀ i, Continuous (f i)) (cg : ∀ i, Continuous (g i))
    (d : ∀ i e, Edge D m e (f i e) (g i e))
    (zero : residual v D = 0) (I : Finset ι) (off : ∀ i ∉ I, g i = 0) :
    Toll D m (∑ i ∈ I, ∫ e, f i e ∂(v i).law)
      (∑ i ∈ I, ∫ e, g i e ∂(v i).law) := by
  intro E W w
  have le (i) := average E (unit i) (cf i) (cg i) (d i) w
  have r := isBoundedSize_residual cop
  constructor
  · rw [Finset.sum_mul]
    exact (Finset.sum_le_sum (fun i _ => (le i).1)).trans
      (((summable_total cop E.obj).sum_le_tsum I
        (fun i _ => (v i).isBoundedSize_total.nonneg _)).trans
          (sub_nonneg.mp (r.nonneg E.obj)))
  · have z : residual v E.quot = 0 := by
      rw [r.add E.short] at zero
      linarith [r.nonneg E.obj,r.nonneg E.quot]
    rw [sub_eq_zero.mp z,Finset.sum_mul,tsum_eq_sum (s := I)]
    · exact Finset.sum_le_sum (fun i _ => (le i).2)
    · intro i hi
      exact le_antisymm (by simpa [off i hi] using (le i).2)
        ((v i).isBoundedSize_total.nonneg _)

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch

