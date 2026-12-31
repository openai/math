module

public import Mathlib.Topology.Separation.Profinite

/-! Totally disconnectedness descends through l.c. open quotients. -/

public section

theorem OAI.Topology.Langlands.IsOpenQuotientMap.totallyDisconnectedSpace_of_lc {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    [LocallyCompactSpace X] [TotallyDisconnectedSpace X]
    {f : X → Y} (hf : IsOpenQuotientMap f) : TotallyDisconnectedSpace Y := by
  suffices TotallySeparatedSpace Y by infer_instance
  apply totallySeparatedSpace_of_t0_of_basis_clopen
  apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun _ h => h.2)
  intro y U hy hU
  obtain ⟨x, rfl⟩ := hf.surjective y
  obtain ⟨K, hK, hx, hk⟩ := exists_compact_subset (hU.preimage hf.continuous)
    (show x ∈ f ⁻¹' U from hy)
  obtain ⟨C, hC, hx', hc⟩ :=
    loc_compact_Haus_tot_disc_of_zero_dim.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hC' := hK.of_isClosed_subset hC.1 hc
  exact ⟨f '' C, ⟨(hC'.image hf.continuous).isClosed, hf.isOpenMap C hC.2⟩,
    ⟨x, hx', rfl⟩, Set.image_subset_iff.mpr (hc.trans hk)⟩
