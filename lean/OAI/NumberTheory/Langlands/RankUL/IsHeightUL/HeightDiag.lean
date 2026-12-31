module

public import OAI.NumberTheory.Langlands.RankUL.IsHeightUL.HeightUL
public import OAI.NumberTheory.Langlands.RawPP.Height.Lsc
public import OAI.NumberTheory.Langlands.RankUL.ULHom

@[expose] public section

namespace OAI.NumberTheory.Langlands.RankUL.IsHeightUL

open Filter Topology

variable {C : Ac} {I : Type} {U : UFrame I} {S T : RankPP C ℝ}
  {Q : RankPP.UL U (fun _ => S) T}

/-- For constant lsc height, relaxation preserves diagonal values. -/
theorem diag {h : S.Height} {k : T.Height}
    (a : Q.IsHeightUL (fun _ => h) k) (hl : h.Lsc)
    {X} (p : S.pred X) :
    k (Q.diag p) = h p := by
  refine le_antisymm (a.le (fun _ => p) tendsto_const_nhds) ?_
  obtain ⟨q,hq,hk⟩ := a.recover (Q.diag p)
  have hq' : Tendsto q U.f (𝓝 p) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simpa [S.dist_eq] using Q.eq_iff.mp hq
  by_contra! hle
  obtain ⟨c,hc,hc'⟩ := exists_between hle
  obtain ⟨_,h₁,h₂⟩ := ((hq'.eventually (hl X p c hc')).and (hk.eventually (gt_mem_nhds hc))).exists
  exact lt_asymm h₁ h₂

end OAI.NumberTheory.Langlands.RankUL.IsHeightUL
