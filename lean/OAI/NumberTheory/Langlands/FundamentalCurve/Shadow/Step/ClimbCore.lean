module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lower
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import OAI.NumberTheory.Langlands.AFExact

/-!
# Image of a lowering

On replacing X by the image of X[-t], its evaluated trace up to s
is precisely its trace on [t,t+s]. Cokernel calculus for the proof.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Step

open ArithmeticIntersections Arith
open scoped Ac ENNReal

variable {R : Arith} {v : Place R} {X Y : R.C}

def core (v : Place R) (t : ℝ) (X : R.C) := (v.lower (-t) X).range

theorem core_epic (v : Place R) (t) {f : Mor X Y} (hf : f.Epic) :
    f.push (core v t X) = core v t Y := by
  rw [core,core,← Mor.range_seq,← v.lower_nat]
  exact ((v.shift_exact _).map_epic hf).range_seq _

variable [TraceKit R] (e : v.Eval)


theorem loss_iso (i : IsoA X Y) : e.loss X = e.loss Y := by
  unfold Place.Eval.loss
  simp_rw [TraceKit.trace_iso e i]

theorem loss_quot {f : Mor X Y} (hf : f.Epic) (U : Sb Y) :
    e.loss U.quot = e.loss (f.pull U).quot :=
  loss_iso e ((hf.seq U.proj_epic).iso (f.pull U).proj_epic
    (by rw [Mor.ker_seq,Sb.ker_proj,Sb.ker_proj]))

theorem loss_step (f : Mor X Y) (U : Sb Y) :
    e.loss U.quot = e.loss (f.pull U).quot + e.loss (f.range ⊔ U).quot := by
  rw [TraceKit.loss_short e (f ≫ₐ U.proj).range.short,
    ← loss_iso e (f ≫ₐ U.proj).quotKerIsoRange,
    loss_quot e U.proj_epic (f ≫ₐ U.proj).range,
    Mor.ker_seq,Sb.ker_proj,Mor.range_seq,Mor.pull_push,Sb.ker_proj]

theorem loss_corequot {t} (ht : 0 ≤ t) (X) :
    e.loss (core v t X).quot = ENNReal.ofReal (e.trace X t) := by
  have k : 0 - -t = t := by simp
  rw [← k,← TraceKit.len_reduce, ← TraceKit.loss_eq_len e (v.isLocal_reduce ..), k]
  apply loss_iso
  apply (core v t X).proj_epic.iso ((v.shiftUnit X).inv_epic.seq (v.proj_epic (-t) 0 X))
  rw [Sb.ker_proj,Mor.ker_seq, ← ExactA.iff_range.mp (v.proj_exact (neg_nonpos.mpr ht) X),
    core,Place.lower,Mor.range_seq,IsoA.push_eq_pull]

omit [TraceKit R] in
theorem core_add (v : Place R) {s t} (hs : 0 ≤ s) (ht : 0 ≤ t) (X) :
    (core v t X).incl.push (core v s (core v t X).obj) = core v (t+s) X := by
  rw [core,← core_epic v _ ((v.lower (-t) X).factor_epic),
    ← Mor.seq_push,Mor.factor_incl,core,← Mor.range_seq,
    v.lower_lower (neg_add t s).symm (neg_nonpos.mpr ht) (neg_nonpos.mpr hs)]
  exact (v.shiftMul ..).hom_epic.range_seq _

theorem trace_core {s t} (hs : 0 ≤ s) (ht : 0 ≤ t) (X) :
    e.trace X (t+s) = e.trace (core v t X).obj s + e.trace X t := by
  apply (ENNReal.ofReal_eq_ofReal_iff (e.trace_nonneg ..)
    (add_nonneg (e.trace_nonneg ..) (e.trace_nonneg ..))).mp
  rw [ENNReal.ofReal_add (e.trace_nonneg ..) (e.trace_nonneg ..),
    ← loss_corequot e hs,← loss_corequot e ht,← loss_corequot e (add_nonneg ht hs),
    loss_step e (core v t X).incl,← core_add v hs ht,
    (core v t X).incl_monic.pull_push, sup_eq_left.mpr (Mor.push_le_range ..),Sb.range_incl]

theorem done_iff_core {t} (ht : 0 ≤ t) (X) :
    e.Done X t ↔ e.loss (core v t X).obj = 0 := by
  rw [Place.Eval.Done,TraceKit.loss_short e (core v t X).short,loss_corequot e ht]
  constructor
  · intro h
    apply bot_unique
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp (by
      rw [add_comm]
      simpa using h)
  · intro h; rw [h,zero_add]

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Step
