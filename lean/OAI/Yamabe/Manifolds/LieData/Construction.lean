module
public import OAI.Yamabe.Manifolds.Lie.Structure

namespace OAI

/-! Constructor of LieGroup -/

@[expose] public noncomputable section
namespace Yamabe.Manifolds
open Filter Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [Space G]

theorem LieData.exists_mark (d : LieData G) : ∃ m, d.ValidChartDomain m := by
  classical
  have ez : d.exp 0 = 1 := by simpa using (d.exp_add_smul 0 0 0).symm
  have lz : d.log 1 = 0 := by simpa [ez] using d.log_exp_eventually.self_of_nhds
  have hs := d.smoothAt_log.test
  simp at hs
  have hc : Tendsto d.log (𝓝 1) (𝓝 0) := by
    simpa [ContinuousWithinAt, lz] using hs.self_of_nhds.continuous
  have h := hs.eventually_nhds.and (d.exp_log_eventually.and (hc.eventually d.log_exp_eventually.eventually_nhds))
  obtain ⟨s,hsub,hs,h1⟩ := mem_nhds_iff.mp h
  let m (x : G) := if x ∈ s then x else 1
  have hm (x) : m x = x ↔ x ∈ s := by
    by_cases hx : x ∈ s
    · simp [m,hx]
    · have : 1 ≠ x := by rintro rfl; contradiction
      simp [m,hx,this]
  exact ⟨m, (hm _).mpr h1, by simpa [hm] using hs,
    fun {x} hx => ⟨by simpa using (hsub ((hm x).mp hx)).1⟩,
    fun hx => (hsub ((hm _).mp hx)).2.1,
    fun hx => (hsub ((hm _).mp hx)).2.2⟩

/-- Construct an LieGroup just from LieData, choosing technical fields. -/
abbrev LieGroup.of (d : LieData G) : LieGroup G :=
  ⟨d, d.exists_mark.choose, d.exists_mark.choose_spec⟩

end Yamabe.Manifolds

end

end OAI
