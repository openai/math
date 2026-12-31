module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Probe
import OAI.NumberTheory.Langlands.Ratio
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionBasic
import OAI.NumberTheory.Langlands.FullSub.AbelFullSub
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import OAI.NumberTheory.Langlands.AFExact

/-! Normalized trace is a probe. -/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} (v : R.Place)

def sub : FullSub R.C where
  mem := v.IsLocal
  zero := v.isLocal_zero
  add := Place.IsLocal.bip

instance : (sub v).Stable :=
  (sub v).stable_of_chosen
    (fun f h _ => Place.IsLocal.of_monic h f.ker.incl_monic)
    (fun f _ h => Place.IsLocal.of_epic h f.range.proj_epic)

variable {v} [TraceKit R] (e : v.Eval)

public theorem _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.trace_reading (d : ℝ) : IsReading (fun X => e.trace X d) := by
  have he : e.len 0 = 0 := by
    simpa using e.len_exact v.isLocal_zero (isoshort (IsoA.refl 0))
  let l : Length (sub v).cat ℝ := {
    toFun X := e.len ((sub v).incl X)
    zero := he
    nonneg _ := e.len_nonneg _
    add := fun h => by
      rw [e.len_exact ((sub v).incl_mem _) ((sub v).incl_exact h)]
  }
  refine ⟨_, inferInstance, (sub v).lift (v.reduce 0 d) (v.isLocal_reduce _ _), l,
    (R.rightExact_right _), ?_⟩
  funext X
  change e.len (v.reduce _ _ X) = _
  rw [e.len_reduce, sub_zero]

public theorem traceProbe {S : Arith} (i : Map S R) {d} (hd : 0 < d) :
    IsProbe (fun X => e.trace (i.c X) d / d) 1 where
  read := ((e.trace_reading d).div hd.le).precomp i.exactC.rightExact
  bundle X _ := by
    have ht : e.trace (i.c X) d = S.rk X * max d 0 :=
      (e.trace_bundle (i.bundle (Bundle.of X)) d).trans
        (congrArg (· * _) (i.rank_eq _))
    rw [ht, max_eq_left hd.le, mul_div_cancel_right₀ _ hd.ne', one_mul]

end OAI.NumberTheory.Langlands.FundamentalCurve
