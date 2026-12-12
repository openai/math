module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.CompactFrames
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.DiskImmersion

/-!
# Existence of immersion on the leaking compactum; ImmersionExistence assembly

For the final induction, if there is a counterexample there is a
minimal compact one. But unless it's empty one can shave off a disk
at the boundary (Basin.restore).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set Filter Metric
open scoped Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

open Line

variable [IsSurface S] [CompactSpace S] {W : Set S}

private lemma minimal_bad (hn : ¬ Restored W) (hw : IsClosed W) :
    ∃ m ⊆ W, Minimal (fun m => IsClosed m ∧ ¬ Restored m) m := by
  refine zorn_superset_nonempty {_m | _} ?_ W ⟨hw,hn⟩
  intro d hs hd hn
  have : Nonempty d := hn.to_subtype
  refine ⟨⋂ i : d, i.val, ⟨isClosed_iInter fun i => (hs i.property).1, ?_⟩,
    fun _ hu => iInter_subset _ (⟨_,hu⟩ : d)⟩
  rintro ⟨f,hf,g⟩
  have ho : IsOpen {x | Coord f x} := isOpen_iff_mem_nhds.mpr fun _ h => Coord.eventually h
  obtain ⟨i,hi⟩ := ho.isClosed_compl.isCompact.elim_directed_cover (fun i : d => i.valᶜ)
    (fun i => (hs i.property).1.isOpen_compl) (by
      rw [← compl_iInter]
      exact compl_subset_compl.mpr fun x => g x)
    (by
      intro i j
      rcases hd.total i.property j.property with h|h
      · exact ⟨i,le_rfl,compl_subset_compl.mpr h⟩
      · exact ⟨j,compl_subset_compl.mpr h,le_rfl⟩)
  exact (hs i.property).2 ⟨f,hf, fun _ hx => compl_subset_compl.mp hi hx⟩

private lemma minimal_clopen (hw : Minimal (fun m : Set S => IsClosed m ∧ ¬ Restored m) W) :
    IsClopen W := by
  refine ⟨hw.1.1,isOpen_iff_mem_nhds.mpr fun x hx => ?_⟩
  obtain ⟨c,hc,rfl,_⟩ := Tile.exists_disk (univ_mem (f := 𝓝 x)) (show (0:ℝ) < 4 by norm_num)
  have hc1 : Basin c 1 := by
    unfold Basin; rw [hc]; exact closedBall_subset_ball (by norm_num)
  refine mem_of_superset (hc1.op.mem_nhds ⟨0,mem_ball_self zero_lt_one,rfl⟩) ?_
  rintro _ ⟨z,hz,rfl⟩
  by_contra hn
  let d := c.affine 1 z one_ne_zero
  have hd : Basin d 2 := by
    intro y hy
    rw [Tile.affine_source,hc,mem_preimage,one_mul,mem_ball_zero_iff]
    exact (norm_add_le ..).trans_lt
      ((add_lt_add_of_le_of_lt (mem_closedBall_zero_iff.mp hy)
        (mem_ball_zero_iff.mp hz)).trans (by norm_num))
  have lt : (1:ℝ) < 2 := by norm_num
  have bad : ¬ Restored (W \ inside d 1) := fun h =>
    hw.1.2 (hd.restore zero_lt_one lt hw.1.1.isCompact (by simpa [d]) h)
  exact (hw.2 ⟨hw.1.1.inter (hd.mono lt.le).op.isClosed_compl,bad⟩
    inter_subset_left hx).2 ⟨-z,by simpa using hz,by simp [d]⟩

lemma ComponentwiseProper.restored (hw : ComponentwiseProper W) : Restored W := by
  by_contra hn
  obtain ⟨m,sub,h⟩ := minimal_bad hn hw.compact.isClosed
  exact h.1.2 ⟨0,fun _ => regular_zero.mero,fun x hx =>
    (hw.misses x (((minimal_clopen h).connectedComponent_subset hx).trans sub)).elim⟩

theorem ImmersionExistence.of_prerequisites : ImmersionExistence where
  curve h :=
    let ⟨_,_,g⟩ := h.restored
    ⟨_,g⟩
  frame h := exists_frame h
  exists_acyclic := Line.exists_acyclic _

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
