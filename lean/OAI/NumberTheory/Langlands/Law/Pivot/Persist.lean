module

public import OAI.NumberTheory.Langlands.Law.Lift
public import OAI.NumberTheory.Langlands.Law.Low

/-!
# Persistence of PP lower bounds and the score estimate
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Law.Pivot

open Filter
open scoped Ac Topology

variable {C A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
variable [Serre.Available.{0}]
variable {F G : AF C A} {v : Pivot F G} {d : ℝ} {I : Type}

theorem Low.step (h : v.Low d) (U : UFrame I) :
    (v.map (U.rankedDiag A)).Low d := by
  let P := U.ranked (fun _ => A)
  let j : AF A P.Seq := {
    obj := fun X => P.repr (U.rankedDiag A X)
    map := fun f => P.seqMor _ _ (fun _ => f)
    map_aid := fun _ => rfl
    map_seq := fun _ _ => rfl
    map_add := fun _ _ => rfl
  }
  let z := v.map j
  change (z.map P.qT.toAF).Low d
  apply low_of_raw P
  intro a V
  change d * len _ (P.q a) ≤ (z.map P.qT.toAF).expense (V.ferry P.qT.toAF)
  rw [expense_transport z V P.qT P.q_exact]
  have t (X : P.Seq) :
      Tendsto (fun i => len A (P.eval i X)) U.f (𝓝 (len _ (P.qT X))) :=
    U.ranked_transfers _ (P.q X)
  refine le_of_tendsto_of_tendsto' ((t a).const_mul d) ((t _).add (t _)) (fun i => ?_)
  exact le_trans (h (V.ferry (P.eval i)))
    (z.expense_transport V (P.evalT i) (P.eval_exact i)).le

theorem low_via {U : UFrame I} {W : Step U A} (w : len _ W = 1) :
    (v.map (via U W)).Low d ↔ v.Low d := by
  refine ((v.map (U.rankedDiag A)).low_battery_iff w _).trans ⟨?_,fun h => h.step U⟩
  exact Low.of_map (U.rankedDiagT A) (U.rankedDiag_scales A)

theorem field_low {p} (h : p ∈ fieldSet F G) (v : Pivot F G) :
    v.Low (p v) := by
  obtain ⟨I,U,W,t,w,rfl⟩ := h
  exact (low_via w).mp (low_points t _)

end OAI.NumberTheory.Langlands.Law.Pivot
