module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Global
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Check
public import OAI.NumberTheory.Langlands.OCGlobal
public import OAI.NumberTheory.Langlands.OC.Rank
import OAI.NumberTheory.Langlands.OC.Space.SpaceRank

/-!
# Raw API from ordinary rank theorems
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric


open OC Filter

theorem rawAPI [WireAPI] [RankAPI] : RawAPI where
  admission _ _ := Mat.admission
  adm := by
    rintro _ _ _ _ _ ⟨b,h⟩
    exact ⟨_, h.budget⟩
  rank r X := (r.good ⊥).rank_wire X
  same r _ X Y Z _ _ h h' e := tendsto_nhds_unique_of_eventuallyEq
    (r.rank_map X Y h) (r.rank_map X Z h') <| e.mono fun i hi => by dsimp; rw [hi]
  onto := by
    intro s B hv r F X Y A h e
    by_contra ne
    apply not_lt_of_ge _ ((len_faithful B.R.G).sb_strictMono _ (lt_top_iff_ne_top.mpr ne))
    refine le_of_eq (((len B.R.G).sb_top _).trans (((r.good ⊥).rank_wire Y).trans ?_))
    refine tendsto_nhds_unique_of_eventuallyEq Y.space.tendsto_rank (r.rank_map X Y h) ?_
    have hg : X.space.grade = Y.space.grade := Mat.admission.grade h
    exact e.mono fun i hi => by dsimp; rw [hi, hg]

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric

