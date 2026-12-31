module

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Encoder.Gearshift

/-!
# Trace bound for unperturbed integrated profit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Encoder

open scoped Ac
variable {C D M : Ac.{0}} [Tensor C] [Tensor D]
    [Abel C] [Abel D] [Abel M] [Measured D] [LengthComplete D]
    {W : Backstage C M} {f : TFun C D}
variable {J L I : Type} [Fintype J] [Fintype I]
variable {B : Book M J L} {q : Params} {X : Block W f I} (e : Encoder B q X)
open Finset CubeTrace
open MeasureTheory

abbrev profit (x) := (asDegree (e.objective x)).profit

private def err (_e : Encoder B q X) :=
  q.span * (q.temp * (q.R ^ 2 * rk (⊤ : Sb X.out)))

variable {x : J → ℝ}

private lemma tick (w) {t : ℝ} (ht : |t| ≤ q.span) :
    |t * e.size w - t * rk w.1| ≤ e.err := by
  have := e.lab.valid.span_pos
  rw [← mul_sub,size, add_sub_cancel_left,abs_mul,abs_of_nonneg
    (mul_nonneg e.lab.valid.temp_pos.le (e.mass_nonneg _))]
  exact mul_le_mul ht (mul_le_mul_of_nonneg_left (e.mass_le _) e.lab.valid.temp_pos.le)
    (mul_nonneg e.lab.valid.temp_pos.le (e.mass_nonneg _)) this.le

private lemma diff (hx : InCube x) {t} (ht : |t| ≤ q.span) :
    |e.val x t - e.profit x t| ≤ e.err := by
  rw [abs_sub_le_iff, sub_le_iff_le_add, sub_le_iff_le_add]
  constructor
  · apply ciSup_le
    intro w
    change _ ≤ _ + (asDegree (e.objective x)).profit t
    linarith only [(e.regular hx).le_profit t w.1,e.le_objective hx w,(abs_le.mp (e.tick w ht)).1]
  · rw [profit,(e.regular hx).profit_eq, sub_le_iff_le_add]
    set u := (slope (e.objective x)).ge t
    apply e.objective_le
    intro v
    linarith only [e.le_val hx t (u,v), (abs_le.mp (e.tick (u,v) ht)).2]


variable [DecidableEq J]

def bill (x : J → ℝ) := ∫ t in -q.span..q.span, e.profit x t
private def bill' (e : Encoder B q X) (x : J → ℝ) := ∫ t in -q.span..q.span, e.val x t

private lemma bills (hx : InCube x) (hn : 0 < rk (⊤ : Sb X.out)) :
    |e.bill' x - e.bill x| ≤ e.err * (q.span + q.span) := by
  have hpos := e.lab.valid.span_pos
  have i : IntervalIntegrable (e.profit x) volume (-q.span) q.span :=
    (asDegree _).profit_antitone.intervalIntegrable
  have i' : IntervalIntegrable (e.val x) volume (-q.span) q.span :=
    ((e.trace_good hn).continuous hx).intervalIntegrable ..
  rw [bill',bill, ← intervalIntegral.integral_sub i' i,
    ← Real.norm_eq_abs, ← sub_neg_eq_add, ← abs_of_nonneg (sub_nonneg_of_le
      (show -q.span ≤ q.span by linarith))]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  rw [Set.uIoc_of_le (by linarith : -q.span ≤ q.span)] at ht
  rw [Real.norm_eq_abs]
  exact e.diff hx (abs_le.mpr ⟨ht.1.le,ht.2⟩)

open scoped BigOperators

theorem trace (hn : 0 < rk (⊤ : Sb X.out)) :
    (𝔼 ξ, e.bill (corner ξ)) ≤ e.bill 0 + rk (⊤ : Sb X.out) := by
  calc
    _ ≤ 𝔼 ξ, (e.bill' (corner ξ) + e.err * (q.span + q.span)) := by
      refine expect_le_expect fun ξ _ => ?_
      linarith only [(abs_le.mp (e.bills (corner_inCube ξ) hn)).1]
    _ ≤ _ := by
      simp only [expect_add_distrib,Fintype.expect_const]
      apply (add_le_add_left (e.trace_good hn).trace_bound _).trans
      change e.bill' 0 + _ + _ ≤ _
      have k := (abs_le.mp (e.bills (show InCube (0 : J → ℝ) from fun _ => by simp) hn)).2
      unfold err at k ⊢
      linarith only [k,mul_le_mul_of_nonneg_right e.lab.valid.temp_error hn.le,
        mul_le_mul_of_nonneg_right (e.lab.valid.trace_error e.lab.tiny) hn.le]

end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Encoder
