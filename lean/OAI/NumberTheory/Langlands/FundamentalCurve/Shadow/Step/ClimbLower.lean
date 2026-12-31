module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Step.ClimbCore
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Step.ClimbQ
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Step.ClimbNarrow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EdgeLocal

/-!
# Narrowing by a lowering

Narrow the target of a graph by t, using the map of bundles given
by lowering. The new cokernel on the target side is the t-core of
the old one. The new loss on the source side is increased exactly
by the old raw rank at t.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Step

open ArithmeticIntersections Arith
open scoped Ac ENNReal

variable {R : Arith} {v : Place R}
variable {A B : R.Bundle} {f : Mor A.gen B.gen}


public theorem rat_in (A : R.Bundle) (v : Place R) (t : ℝ) :
    A.Rat (A.shift v t) (aid A.gen) := by
  rcases le_total 0 t with h|h
  · exact v.map_raise h A ▸ A.rat_map (A.shift v t) _
  · apply Bundle.Rat.inv (A := A.shift v t) (B := A) (e := IsoA.refl _)
    change (A.shift v t).Rat A (aid _)
    exact v.map_lower h A ▸ (A.shift v t).rat_map A _

public theorem rat_out (A : R.Bundle) (v : Place R) (t : ℝ) :
    (A.shift v t).Rat A (aid A.gen) :=
  Bundle.Rat.inv (A := A) (B := A.shift v t) (e := IsoA.refl _) (rat_in ..)

public theorem rat_shift (v : Place R) (t) :
    A.Rat (B.shift v t) f ↔ A.Rat B f :=
  ⟨fun h => by rw [← Mor.seq_aid f]; exact h.seq (rat_out ..),
   fun h => by simpa using h.seq (rat_in B v t)⟩

private theorem down_quot (t : ℝ) {X} (U : Sb X) :
    Nonempty (IsoA ((v.lower (-t) X).pull U).quot (core v t U.quot).obj) := by
  rw [← core_epic _ _ U.proj_epic,core,← Mor.range_seq]
  have k : (v.lower (-t) X ≫ₐ U.proj).ker = (v.lower (-t) X).pull U := by
    rw [Mor.ker_seq,Sb.ker_proj]
  rw [← k]
  exact ⟨Mor.quotKerIsoRange _⟩

private theorem target_data (v : Place R) (hf : A.Rat B f) {t} (ht : 0 ≤ t) :
    let C := B.shift v (-t)
    Nonempty (IsoA (A.im C f).quot (core v t (A.im B f).quot).obj) ∧
    A.domain C f ≤ A.domain B f ∧
    (A.src B f).pull (A.domain C f) = (A.tgt B f).pull (core v t B.obj) := by
  intro C
  have low := v.map_lower (neg_nonpos.mpr ht) B
  have h : f ≫ₐ C.map B (v.lower (-t) B.obj) = f := by rw [low]; exact Mor.seq_aid _
  have m : (C.map B (v.lower (-t) B.obj)).Monic := by rw [low]; exact (IsoA.refl _).hom_monic
  have g := (rat_shift v (-t)).mpr hf
  refine ⟨?_, narrow_domain _ hf g h m⟩
  rw [narrow_im _ hf g h m]
  exact down_quot ..

variable [SlopeKit R] (e : v.Eval)

public theorem source_core (hf : A.Rat B f) {t} (ht : 0 ≤ t) :
    e.loss ((A.shift v (-t)).domain B f).quot = e.loss (core v t (A.domain B f).quot).obj := by
  obtain ⟨i⟩ := down_quot (v := v) t (A.domain B f)
  rw [← loss_iso e i, ← hf.domain_pre (C := A.shift v (-t)),
    v.map_lower (neg_nonpos.mpr ht)]
  exact congrArg (fun x => e.loss ((A.shift v (-t)).domain B x).quot) (Mor.aid_seq f).symm


public theorem target_raw (hf : A.Rat B f) {t s} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    raw e A B f (t+s) = raw e A B f t + raw e A (B.shift v (-t)) f s := by
  obtain ⟨i⟩ := (target_data v hf ht).1
  unfold raw
  rw [TraceKit.trace_bundle,TraceKit.trace_bundle,TraceKit.trace_bundle,
    max_eq_left (add_nonneg ht hs),max_eq_left ht,max_eq_left hs,trace_core e hs ht,
    TraceKit.trace_iso e i,show (B.shift v (-t)).rank = B.rank from rfl]
  ring

private theorem loss_tgt {t} (ht : 0 ≤ t) (A B : R.Bundle) (f) :
    e.loss ((A.tgt B f).pull (core v t B.obj)).quot =
      ENNReal.ofReal (raw e A B f t) := by
  let U := A.im B f
  have h : ENNReal.ofReal (e.trace B.obj t) =
      e.loss ((A.tgt B f).pull (core v t B.obj)).quot +
        ENNReal.ofReal (e.trace U.quot t) := by
    rw [← loss_corequot e ht,loss_step e (A.tgt B f),A.range_tgt, ← loss_corequot e ht,
      loss_quot e U.proj_epic,← core_epic v t U.proj_epic,Mor.pull_push,Sb.ker_proj,sup_comm]
  have n : ENNReal.ofReal (e.trace U.quot t) ≠ ⊤ := ENNReal.ofReal_ne_top
  apply (ENNReal.add_left_inj n).mp
  rw [← h,raw]

  rw [← ENNReal.ofReal_add (sub_nonneg.mpr
    (TraceKit.trace_le_of_epic e U.proj_epic t)) (e.trace_nonneg ..),
    sub_add_cancel]

public theorem target_loss (hf : A.Rat B f) {t} (ht : 0 ≤ t) :
    e.loss (A.domain (B.shift v (-t)) f).quot =
      ENNReal.ofReal (raw e A B f t) + e.loss (A.domain B f).quot := by
  obtain ⟨-,le,pb⟩ := target_data v hf ht
  rw [loss_step e (A.src B f),A.range_src,sup_eq_left.mpr le,pb,loss_tgt e ht]

open Set

public theorem layer_eq (hf : A.Rat B f) {t} (ht : 0 ≤ t) :
    layer e A B f t = layer e A (B.shift v (-t)) f 0 := by
  have x : HasDerivWithinAt (fun s => raw e A B f (t+s))
      (layer e A B f t) (Ioi 0) 0 := by
    have maps : MapsTo (fun s => t+s) (Ioi 0) (Ioi (t+0)) :=
      fun _ h => add_lt_add_right (mem_Ioi.mp h) t
    simpa only [path,add_zero,id,mul_one]  using!
      ((path e A B f).deriv (add_nonneg ht (le_refl 0))).comp 0
        ((hasDerivWithinAt_id 0 (Ioi (0:ℝ))).const_add t) maps
  have y := ((path e A (B.shift v (-t)) f).deriv (le_refl 0)).const_add (raw e A B f t)
  rw [← x.derivWithin (uniqueDiffWithinAt_Ioi _)]
  exact (y.congr (fun _ h => target_raw e hf ht (mem_Ioi.mp h).le)
    (target_raw e hf ht le_rfl)).derivWithin (uniqueDiffWithinAt_Ioi _)

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Step
