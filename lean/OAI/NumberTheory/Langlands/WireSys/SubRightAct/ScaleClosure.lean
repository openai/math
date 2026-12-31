module

public import OAI.NumberTheory.Langlands.WireSys.Action
public import OAI.NumberTheory.Langlands.ResolutionRegular
public import OAI.NumberTheory.Langlands.WireSys.MetricClosure
import OAI.NumberTheory.Langlands.WireSys.Sub.OptimizedClosure

/-!
# Degree scaling from an optimized dense subsystem

Use recoverability of the degree at the closure via large finite tilts.
-/

namespace OAI.NumberTheory.Langlands.WireSys.SubRightAct

open ArithmeticIntersections Arith TimeGroup

variable {R : Arith} [R.NeutralTensor] {G : Type*} [Group G]
    {D E : R.wires.SubRightAct (TimeGroup G)}

omit [Group G] in
private theorem scale_grow (z : TimeGroup G) {u v : EReal} (h : u ≤ v) :
    ↑(scale z) * u ≤ ↑(scale z) * v :=
  mul_le_mul_of_nonneg_left h (by exact_mod_cast (scale_pos z).le)

private theorem scale_cancel (z : TimeGroup G) (u : EReal) :
    ↑(scale z) * (↑(scale z⁻¹) * u) = u := by
  rw [← mul_assoc, ← EReal.coe_mul, ← scale_mul, mul_inv_cancel, scale_one, EReal.coe_one, one_mul]

variable [R.Coherent]

private theorem dense_aux (hs : D.ScalesDegree) (ho : D.sub.Optimized)
    (h : D ≤ E) (hd : E.sub ≤ D.sub.metricClosure)
    (z : TimeGroup G) {X} {p : R.wires.pred X} (hp : E.sub.mem p) :
    R.wireDeg p ≤ ↑(scale z⁻¹) * R.wireDeg (E.eval z p) := by
  by_contra! hlt
  obtain ⟨r, hr, hr'⟩ := EReal.exists_between_coe_real hlt
  suffices hv : ↑(scale z) * (r : EReal) ≤ R.wireDeg (E.eval z p) by
    apply hr.not_ge
    have e := scale_cancel z⁻¹ (r : EReal)
    rw [inv_inv] at e
    exact e.symm.trans_le (scale_grow z⁻¹ hv)

  have hc : IsClosed {q : R.wires.pred X | ↑(scale z) * (r : EReal) ≤ R.wireDeg q} :=
    (Coherent.usc (R.ofN X)).isClosed_preimage _
  apply hc.closure_subset
  rw [Metric.mem_closure_iff]
  intro ε he
  have recov : p ∈ closure {q : R.wires.pred X | D.sub.mem q ∧ (r : EReal) < R.wireDeg q} :=
    Bundle.TestsTilt.recovery ((Sub.optimized_iff _).mp ho X) (hd hp) hr'
  obtain ⟨q, ⟨hq, hq'⟩, d⟩ := Metric.mem_closure_iff.mp recov ε he
  refine ⟨E.eval z q, ?_, ?_⟩
  · rw [Set.mem_ofPred, ← h.2 z hq, hs z hq]
    exact scale_grow z hq'.le
  · erw [E.eval_of_mem z hp, E.eval_of_mem z (h.1 hq), Emb.dist_app, Emb.dist_app]
    exact d

public theorem ScalesDegree.of_dense (hs : D.ScalesDegree) (ho : D.sub.Optimized)
    (h : D ≤ E) (hd : E.sub ≤ D.sub.metricClosure) : E.ScalesDegree := by
  intro z X p hp
  apply le_antisymm
  · have h' := dense_aux hs ho h hd z⁻¹ (E.eval_mem z p)
    rwa [← E.eval_mul, mul_inv_cancel, E.eval_one hp, inv_inv] at h'
  · exact (scale_grow z (dense_aux hs ho h hd z hp)).trans (scale_cancel _ _).le

end OAI.NumberTheory.Langlands.WireSys.SubRightAct
