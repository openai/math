module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Watch.WatchTerm
import OAI.NumberTheory.Langlands.PPTerm.TermCospan
import OAI.NumberTheory.Langlands.RawPP.Length.FreeLength
import OAI.NumberTheory.Langlands.RawPP.Length.LengthVal
import OAI.NumberTheory.Langlands.PP.Prod

/-! Variable-free trial length reduction. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Watch

public theorem RangeAPI.proved : RangeAPI := by
  constructor
  intro C X t
  obtain ⟨Y,Z,f,g,h⟩ := t.exists_ppair
  refine ⟨⟨_,_,bip.map (aid X) g⟩,⟨_,_,bip.desc f g⟩,fun S => ?_⟩
  rw [h, S.len.ppair, sub_add_eq_add_sub]
  change _ = S.len.rank (bip.map (aid X) g) - S.len.rank _
  congr 1
  unfold RawPP.Length.rank
  symm
  rw [← S.prod_top_top, S.map_bip_map_prod, S.len.prod]

end OAI.NumberTheory.Langlands.FundamentalCurve.Watch
