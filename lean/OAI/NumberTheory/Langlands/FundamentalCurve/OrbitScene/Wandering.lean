module

public import OAI.NumberTheory.Langlands.SceneSupport

/-! Wandering stabilizers at any Lie level. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith WireSys.SubRightAct

variable {B : Base} [B.R.NeutralTensor]
    {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
    {L : ℝ} {t : Tape B.P L} {l : t.Label G} {m : PrimeMotion B.P G}

theorem OrbitScene.wandering [CompactSpace m.Spec] (h : OrbitScene l m)
    {x : m.Pt} (hx : ¬ IsCompact (MulAction.orbit (TimeGroup G) x))
    (z : TimeGroup G) (hz : z • x = x) : z = 1 := by
  by_contra ne
  obtain ⟨_,hd,-,hp⟩ := Profile.ContactTest.exists_pos isOpen_univ trivial ne
  obtain ⟨_,_,_,-,-,M,ht,-,c,hc,hf⟩ := h.plateau_fix hd hp
  let S := {y : m.Spec | y M = c}
  have hs : IsCompact S := (isClosed_eq (Point.continuous_apply M) continuous_const).isCompact
  have hs' : S ⊆ Set.range Pt.toPoint := by
    rw [Pt.range]
    rintro _ (hy : _ = c) (rfl : _ = _)
    exact hc.ne ((m.H.rk_eq_zero.mpr ht).symm.trans hy)
  let f (p : G × m.Pt) := ((1,p.1) : TimeGroup G) • p.2
  have cp : Continuous (fun p : G × m.Pt => ((1,p.1) : TimeGroup G)) :=
    continuous_const.prodMk continuous_fst
  have cfg : IsCompact (f '' (Set.univ ×ˢ (Pt.toPoint ⁻¹' S))) :=
    (isCompact_univ.prod (Pt.embedding.isInducing.isCompact_iff.mpr (by
      rwa [Set.image_preimage_eq_of_subset hs']))).image (cp.smul continuous_snd)
  refine hx (cfg.of_isClosed_subset ?_ ?_)
  · rw [← isOpen_compl_iff]
    refine isOpen_iff_forall_mem_open.mpr fun y hy =>
      ⟨_, ?_, (h.spec.orbit y).isOpen_range, 1, one_smul _ _⟩
    rintro _ ⟨w,rfl⟩ ⟨v,hv⟩
    exact hy ⟨w⁻¹*v, by dsimp at hv ⊢; rw [mul_smul,hv,inv_smul_smul]⟩
  · rintro _ ⟨w,rfl⟩
    let u : TimeGroup G := (w.1,1)
    refine ⟨(w.2,u • x),⟨trivial,hf (u • x) ?_⟩,?_⟩
    · rw [← mul_smul, show z * u = u * z by ext <;> simp [u,mul_comm z.1], mul_smul,hz]
    · show ((1,w.2) : TimeGroup G) • u • x = w • x
      rw [← mul_smul]; congr 1; ext <;> simp [u]

end OAI.NumberTheory.Langlands.FundamentalCurve
