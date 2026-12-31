module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Step.ClimbCore
public import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.AbelSbBasic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion

/-! # Peeling to see one derivative as a tangent -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch
open ArithmeticIntersections Arith
open scoped Ac
open Set

variable {R : Arith} {v : Place R} (e : v.Eval) {t : ℝ}

theorem peeled [SlopeKit R] (X) (ht : 0 ≤ t) :
    e.slope (v.raise t X).range.obj 0 = e.slope X t := by
  let Y := v.shift t X
  have g : Step.core v t Y = (v.raise t X).range := by
    dsimp only [Step.core,Y]
    rw [v.lower_shift (add_neg_cancel t) (neg_nonpos.mpr ht),
      (IsoA.hom_epic _).range_seq,Place.raise,(IsoA.inv_epic _).range_seq]
  rw [← g]
  have y : e.trace Y = e.trace X := by
    ext s
    erw [e.trace_iso (tBraid X (v.line t)), e.trace_tensor_bundle (v.lineBundle t),
      show (v.lineBundle t).rank = 1 from R.rank_unit, one_mul]
  have d : HasDerivWithinAt (fun s => e.trace X (t+s)) (e.slope X t) (Ioi 0) 0 := by
    have m : MapsTo (fun s => t+s) (Ioi 0) (Ioi (t+0)) := fun _ h => add_lt_add_right h t
    simpa only [id, add_zero,mul_one] using!
      (e.hasDeriv_trace X (add_nonneg ht (le_refl _))).comp 0
        ((hasDerivWithinAt_id 0 (Ioi (0:ℝ))).const_add t) m
  rw [← y] at d
  symm
  rw [← d.derivWithin (uniqueDiffWithinAt_Ioi _)]
  apply HasDerivWithinAt.derivWithin _ (uniqueDiffWithinAt_Ioi _)
  exact ((e.hasDeriv_trace _ le_rfl).add_const (e.trace Y t)).congr
    (fun _ h => Step.trace_core _ (mem_Ioi.mp h).le ht _) (Step.trace_core _ le_rfl ht _)

theorem peel_factor (v : Place R) (t : ℝ) {X Y U} [IsBundle U] (f : Mor X (Y ⊗ₒ U)) :
    ∃ g, (v.raise t X).factor ≫ₐ g = f ≫ₐ (v.raise t Y).factor ▷ₐ U := by
  apply (v.raise t X).factor_epic.exists_desc
  have m : ((v.raise t Y).range.incl ▷ₐ U).Monic :=
    (R.exact_right U).map_monic (v.raise t Y).range.incl_monic
  rw [Mor.ker_factor, ← m.ker_seq, Mor.seq_assoc, ← wr_seq, Mor.factor_incl,
    ← (tBraid ..).hom_monic.ker_seq (f ≫ₐ _), Mor.seq_assoc, tBraid_nat,
    ← v.raise_tensor, ← Mor.seq_assoc f, ← Mor.seq_assoc, v.raise_nat, Mor.seq_assoc]
  rw [Mor.ker_seq, ← Mor.pull_bot]
  exact Mor.pull_mono _ bot_le

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch

