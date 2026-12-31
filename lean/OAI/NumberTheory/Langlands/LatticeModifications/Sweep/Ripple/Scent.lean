module
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Ripple.Waft
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Spire.SpireLimit

/-!
# A nearby leading value
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Peak Filter Topology

namespace Ripple

variable {E : Type*} [MetricSpace E] {f : E → Ripple} {w : E} {S : Set E}
  {D : ℕ} {z : ℂ}

/-- The constant-coefficient obligation is robust to simultaneous
approximation (by a pair of nearby weight and nearby predicted origin). -/
lemma rises_near (hf : Wafts f w S)
    (approx : ∀ ε, 0 < ε → ∃ v ∈ S, dist v w ≤ ε ∧
      ∃ y : ℂ, dist y z ≤ ε ∧ (f v).Flow D y) :
    (f w).Rises D z := by
  let Z : Set (E × ℂ) := {p | p.1 ∈ S ∧ (f p.1).Flow D p.2}
  have near : (w,z) ∈ closure Z := by
    apply Metric.mem_closure_iff.mpr
    intro ε pos
    obtain ⟨v,m,h,y,t,a⟩ := approx (ε/2) (by positivity)
    exact ⟨(v,y),⟨m,a⟩,by rw [dist_comm,Prod.dist_eq]; exact
      (max_le h t).trans_lt (by linarith)⟩
  have : (𝓝[Z] (w,z)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp near
  have l : Tendsto Prod.fst (𝓝[Z] (w,z)) (𝓝[S] w) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      continuous_fst.continuousWithinAt
      (mem_of_superset self_mem_nhdsWithin fun _ h => h.1)

  intro c π
  have p := π.continuous_of_finiteDimensional
  apply Spire.of_limit (U := 𝓝[Z] (w,z)) (L := fun x => π x.2)
    (g := fun x a y => ∃ v, f x.1 a (c*a) v ∧ π v = y)
  · filter_upwards [self_mem_nhdsWithin] with _ h
    exact h.2.spire _ _
  · exact (p.comp continuous_snd).continuousWithinAt
  · rintro a _ ⟨v,h,rfl⟩
    obtain ⟨g,rfl,t,b⟩ := hf h
    refine ⟨fun x => π (g x.1), p.continuousAt.tendsto.comp (t.tendsto.comp l), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact ⟨_,b _ hx.1,rfl⟩

lemma rises_of_flow (hf : Wafts f w S) {L : E → ℂ}
    (cl : w ∈ closure S) (ct : ContinuousWithinAt L S w)
    (flow : ∀ v ∈ S, (f v).Flow D (L v)) :
    (f w).Rises D (L w) := by
  have : (𝓝[S] w).NeBot := mem_closure_iff_nhdsWithin_neBot.mp cl
  apply rises_near hf
  intro ε pos
  obtain ⟨v,vS,h,e⟩ : ∃ v ∈ S, v ∈ Metric.ball w ε ∧ L v ∈ Metric.ball (L w) ε := by
    apply Filter.Eventually.exists (f := 𝓝[S] w)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds w pos),
      ct (Metric.ball_mem_nhds _ pos)] with _ a b c
    exact ⟨a,b,c⟩
  exact ⟨v,vS,(Metric.mem_ball.mp h).le,L v,(Metric.mem_ball.mp e).le,flow v vS⟩

end Ripple
end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
