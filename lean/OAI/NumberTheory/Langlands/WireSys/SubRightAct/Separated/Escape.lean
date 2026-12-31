module

public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.Orbit

/-! # Escape on a free orbit -/

public section

namespace OAI.NumberTheory.Langlands.WireSys.SubRightAct
open ArithmeticIntersections FundamentalCurve Filter Topology

variable {R : Arith} [R.NeutralTensor]
  {G : Type} [Group G] [TopologicalSpace G]
  {D : R.wires.SubRightAct G}

theorem Separated.escape [CompactSpace D.Spec]
    (h : D.Separated) (x : D.Pt) (hx : ∀ z : G, z • x = x → z = 1) :
    Tendsto (fun z => D.actPoint z x) (cocompact G) (𝓝 (Point.generic _)) := by
  let f (z : G) := z • x
  have inj : Function.Injective f := by
    intro z w he
    have he' : z • x = w • x := he
    have : w⁻¹ * z = 1 := hx _ (by rw [mul_smul, he', inv_smul_smul])
    exact (inv_mul_eq_one.mp this).symm
  have emb : IsClosedEmbedding f := by
    have en : IsOpenEmbedding f :=
      .of_continuous_injective_isOpenMap (continuous_id.smul continuous_const) inj (h.orbit x)
    refine ⟨en.isEmbedding, isOpen_compl_iff.mp ?_⟩
    refine isOpen_iff_forall_mem_open.mpr fun y hy =>
      ⟨_, ?_, (h.orbit y).isOpen_range, 1, one_smul _ _⟩
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    exact hy ⟨z⁻¹*w, by dsimp [f] at hw ⊢; rw [mul_smul, hw, inv_smul_smul]⟩
  rw [tendsto_nhds]
  intro s hs hg
  have k : IsCompact (Pt.toPoint ⁻¹' (sᶜ) : Set D.Pt) := by
    apply Pt.embedding.isInducing.isCompact_iff.mpr
    rw [Set.image_preimage_eq_of_subset]
    · exact hs.isClosed_compl.isCompact
    · rw [Pt.range]
      exact fun _ hx e => hx ((Set.mem_singleton_iff.mp e).symm ▸ hg)
  have k' := emb.isCompact_preimage k
  change f ⁻¹' Pt.toPoint ⁻¹' s ∈ _
  simpa only [Set.preimage_compl, compl_compl] using k'.compl_mem_cocompact

end OAI.NumberTheory.Langlands.WireSys.SubRightAct
