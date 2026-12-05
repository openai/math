module
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.OpenSubgroup
public import OAI.Yamabe.Manifolds.Lie.Exponential
public import OAI.Analysis.Hilbert.RightInverse
public import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Analysis.Normed.Operator.Banach

namespace OAI

namespace Yamabe.Manifolds
open Filter Topology Set Analysis.Hilbert

public section

variable {G H : Type*}
  [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [Group H] [TopologicalSpace H] [Space H] [LieGroup H]

namespace LieCharts
scoped instance (priority := 50) : LocallyPathConnectedSpace G where
  path_connected_basis x := by
    let φ : Lie G → G := Homeomorph.mulLeft x ∘ Lie.exp G
    have hm : map φ (𝓝 0) = 𝓝 x := by
      unfold φ
      rw [← map_map, Lie.map_exp_nhds, Homeomorph.map_nhds_eq]
      exact congrArg _ (mul_one _)
    rw [← hm, hasBasis_self]
    intro S hS
    obtain ⟨T, ⟨ht, hp⟩, hsub⟩ := (path_connected_basis (0 : Lie G)).mem_iff.mp hS
    have hc : Continuous φ :=
      (Homeomorph.mulLeft x).continuous.comp (Lie.continuous_exp G)
    exact ⟨φ '' T, image_mem_map ht, hp.image hc, image_subset_iff.mpr hsub⟩
end LieCharts
open scoped LieCharts

namespace SmoothGroupHom

theorem isOpenMap_of_surjective_dLie (f : G →G H) (hf : Function.Surjective f.dLie) :
    IsOpenMap f := by
  apply IsTopologicalGroup.isOpenMap_iff_nhds_one.mpr
  have exp : map (Lie.exp G) (𝓝 0) ≤ 𝓝 1 := Lie.tendsto_exp G
  have d : 𝓝 0 ≤ map f.dLie (𝓝 0) := by simpa using (f.dLie.isOpenMap hf).nhds_le 0
  calc 𝓝 1
      = map (Lie.exp H) (𝓝 0) := (Lie.map_exp_nhds H).symm
    _ ≤ map (Lie.exp H) (map f.dLie (𝓝 0)) := map_mono d
    _ = map f (map (Lie.exp G) (𝓝 0)) := by
          have h : Lie.exp H ∘ f.dLie = f ∘ Lie.exp G := funext fun x => (f.map_exp x).symm
          rw [map_map, map_map, h]
    _ ≤ map f (𝓝 1) := map_mono exp

theorem lift_joined (f : G →G H) (hf : Function.Surjective f.dLie)
    {x : G} {y : H} (h : Joined (f x) y) : ∃ z, Joined x z ∧ f z = y := by
  let S := (Subgroup.connectedComponentOfOne G).map f.toMonoidHom
  have ho : IsOpen (S : Set H) := by
    change IsOpen (f '' connectedComponent 1)
    rw [← pathComponent_eq_connectedComponent]
    exact f.isOpenMap_of_surjective_dLie hf _ (IsOpen.pathComponent 1)
  have hc : IsClopen (S : Set H) := ⟨S.isClosed_of_isOpen ho, ho⟩
  have hm : (f x)⁻¹ * y ∈ connectedComponent 1 := by
    rw [← pathComponent_eq_connectedComponent]
    change Joined 1 _
    simpa using (Joined.refl (f x)⁻¹).mul h
  obtain ⟨z, hz, hz'⟩ := hc.connectedComponent_subset S.one_mem hm
  change z ∈ connectedComponent 1 at hz
  rw [← pathComponent_eq_connectedComponent] at hz
  change Joined 1 z at hz
  change f z = _ at hz'
  exact ⟨x * z, by simpa using (Joined.refl x).mul hz, by simp [hz']⟩

theorem lift_joined_one (f : G →G H) (hf : Function.Surjective f.dLie)
    {y : H} (h : Joined 1 y) : ∃ z, Joined 1 z ∧ f z = y :=
  f.lift_joined hf (by simpa using h)

theorem surjective_of_surjective_dLie [PreconnectedSpace H] (f : G →G H)
    (hf : Function.Surjective f.dLie) : Function.Surjective f := by
  intro y
  have h : Joined 1 y := by
    change y ∈ pathComponent 1
    rw [pathComponent_eq_connectedComponent, PreconnectedSpace.connectedComponent_eq_univ]
    trivial
  obtain ⟨z, _, hz⟩ := f.lift_joined_one hf h
  exact ⟨z, hz⟩

theorem exists_section_one (f : G →G H) [Hilbertizable (Lie G)]
    (hf : Function.Surjective f.dLie) :
    ∃ s : H → G, s 1 = 1 ∧ SmoothAt ⊤ s 1 ∧ ∀ᶠ y in 𝓝 1, f (s y) = y := by
  obtain ⟨L, hL⟩ := Hilbertizable.exists_rightInverse f.dLie hf
  refine ⟨fun y => Lie.exp G (L (Lie.log H y)), ?_, ?_, ?_⟩
  · simp
  · exact (Lie.smooth_exp G _).comp ((SmoothAt.of_contDiff L.contDiff).comp (Lie.smoothAt_log H))
  · filter_upwards [Lie.exp_log_ee H] with y hy
    rw [f.map_exp, hL, hy]

end SmoothGroupHom
end
end Yamabe.Manifolds

end OAI
