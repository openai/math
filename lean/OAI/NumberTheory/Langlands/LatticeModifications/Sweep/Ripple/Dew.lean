module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Ripple.Waft
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Ripple.Scent

/-!
# Approximate fitting on a fine mask partition
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Peak Filter Topology

namespace Ripple

variable {M G E : Type*} [MetricSpace E]

/-- Pooled approximation. On fine enough mask partitions, a nearby
weight can be fitted, with each child leading value close to the
corresponding sample `F(center)`. -/
lemma rises_pooled {f : M → E → Ripple} {I : Type*} (r : I → Rain M G)
    (l : Filter I) [l.NeBot]
    {m : M} {D : ℕ} {w : E} {S : Set E} (hf : Wafts (f m) w S)
    {F : G → ℂ} {z}
    (limit : Tendsto (fun n => (r n).read (F ∘ (r n).center)) (Ultrafilter.of l) (𝓝 z))
    (samples : ∀ ε, 0 < ε → ∀ᶠ n in l,
      ∃ v ∈ S, dist v w ≤ ε ∧
        (∃ p, (f m v).Fits p ∧ p.totalDegree ≤ D) ∧
        (∃ c, Pools (fun k => f k v) m c (r n)) ∧
        ∀ i, ∃ p, (f ((r n).mask i) v).Fits p ∧
          dist (ev p 0 0) (F ((r n).center i)) ≤ ε) :
    (f m w).Rises D z := by
  refine rises_near hf fun ε pos => ?_
  obtain ⟨n,lim,v,vS,vw,⟨p,t,d⟩,⟨c,pool⟩,pieces⟩ :=
    ((Metric.tendsto_nhds.mp limit _ (half_pos pos)).and
      ((samples _ (half_pos pos)).filter_mono (Ultrafilter.of_le _))).exists
  refine ⟨v,vS,vw.trans (by linarith),_,?_, t.flow D d⟩
  choose q eq close using pieces
  rw [pools_origin pool t eq]
  exact (dist_triangle _ _ _).trans ((add_le_add ((r n).dist_read close) lim.le).trans
    (by linarith))

end Ripple
end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
