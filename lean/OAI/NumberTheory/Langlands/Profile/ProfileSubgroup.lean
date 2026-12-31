module

public import OAI.NumberTheory.Langlands.Profile.Cell.CellOps

public section

namespace OAI.NumberTheory.Langlands.Profile

open Filter _root_.MeasureTheory Set
open scoped Topology Pointwise

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [Group G]
    [IsTopologicalGroup G] [BorelSpace G] [T2Space G] [CompactSpace G]
    (H : Subgroup G)

private theorem subgroup_tube {U} (hU : U ∈ 𝓝 (1 : TimeGroup G)) {c : ℝ} (hc : 0 < c) :
    ∃ f : Profile G, 0 < f.mass ∧ (∀ h ∈ H, f.right (1,h) = f) ∧
      (∀ z, f z ≤ c) ∧ ∀ z, f z ≠ 0 → ∃ v ∈ U, ∃ h ∈ H, z = v * (1,h) := by
  obtain ⟨W,hW,oW,oneW⟩ := mem_nhds_iff.mp hU
  obtain ⟨K,hK,one,kw⟩ := exists_compact_subset oW oneW
  let i := fun h : G => ((1,h) : TimeGroup G)
  let S := interior K * (i '' (H : Set G))
  have o : IsOpen S := isOpen_interior.mul_right
  have ne : S.Nonempty := ⟨_,mem_mul.mpr ⟨1, one,i 1,⟨1,H.one_mem,rfl⟩,rfl⟩⟩
  have cap := hK.mul (isCompact_range (f := i) (by unfold i; fun_prop))
  let C : Cell G := ⟨S, o.measurableSet, cap.of_isClosed_subset isClosed_closure
    (closure_minimal (mul_subset_mul interior_subset (image_subset_range ..)) cap.isClosed)⟩
  have stable (z : TimeGroup G) (h) (hh : h ∈ H) (hz : z ∈ C) : z * i h ∈ C := by
    obtain ⟨v,hv,_,⟨h',hh',rfl⟩,rfl⟩ := mem_mul.mp hz
    exact mem_mul.mpr ⟨v,hv,_,⟨_,H.mul_mem hh' hh,rfl⟩, by rw [mul_assoc]; simp [i]⟩
  refine ⟨C.layer c, ?_, ?_, ?_, ?_⟩
  · rw [C.mass_layer hc.le]
    exact mul_pos (ENNReal.toReal_pos (o.measure_pos (TimeGroup.kappa G) ne).ne'
      C.measure_lt_top.ne) hc
  · intro h hh
    ext z; rw [right_apply]
    change (C.layer c) (z * (i h)⁻¹) = _
    by_cases he : z ∈ C
    · rw [Cell.layer_mem he,show (i h)⁻¹ = i h⁻¹ by simp [i],
        Cell.layer_mem (stable _ _ (H.inv_mem hh) he)]
    · rw [Cell.layer_notMem he]
      apply Cell.layer_notMem
      intro h'
      exact he (by simpa using stable _ _ hh h')
  · exact fun z => C.layer_apply_le hc.le _
  · intro z hz
    have : z ∈ C := by_contra fun hn => hz (Cell.layer_notMem hn _)
    obtain ⟨v,hv,_,⟨h,hh,rfl⟩,e⟩ := mem_mul.mp this
    exact ⟨v,hW (kw (interior_subset hv)),h,hh,e.symm⟩

theorem subgroup_tubes [SecondCountableTopology G] :
    ∃ f : ℕ → Profile G, (∀ n, 0 < (f n).mass) ∧
      (∀ n h, h ∈ H → (f n).right (1,h) = f n) ∧
      ∀ (U) (_ : U ∈ 𝓝 (1 : TimeGroup G)) (c : ℝ) (_ : 0 < c),
        ∀ᶠ n in atTop, (∀ z, f n z ≤ c) ∧
          ∀ z, f n z ≠ 0 → ∃ v ∈ U, ∃ h ∈ H, z = v * (1,h) := by
  obtain ⟨U,b⟩ := (𝓝 (1 : TimeGroup G)).exists_antitone_basis
  obtain ⟨c,_,cp,t⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose f m inv low shape using fun n => subgroup_tube H (b.mem n) (cp n)
  refine ⟨f,m,inv,fun V hV d hd => ?_⟩
  filter_upwards [b.eventually_subset hV,t.eventually (ge_mem_nhds hd)] with n hv hd'
  refine ⟨fun z => (low n z).trans hd', fun z hz => ?_⟩
  obtain ⟨v,vU,h⟩ := shape n z hz
  exact ⟨v,hv vU,h⟩

end OAI.NumberTheory.Langlands.Profile
