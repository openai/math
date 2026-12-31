module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PersistenceCuts
public import OAI.NumberTheory.Langlands.FundamentalCurve.PhaseCarriesAPI.PhaseCarries
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.PhaseAPI
import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.Base.Preserves.TapeMatches
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Witness

/-! Single-level persistence via phase preservation. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

theorem levelPersistence_of_apis [HaveCanSpec] [HaveTiltTrick]
    [TapeMap.PhaseAPI] [PhaseCarriesAPI] : LevelPersistenceAPI where
  extend := by
    intro B C _ _ _ _ m hs hp G _ _ _ _ _ d hd
    obtain ⟨t,l,ht,hl⟩ := hd.exists_witness
    have hu := hp.tape_matches hs
    have hm := hu.mono (Set.subset_univ t.uses)
    have ht' := TapeMap.TapeAPI.full_map hm ht
    have hl' := TapeMap.PhaseAPI.phase_map hm hl
    exact ⟨hl'.isLevel ht', PhaseCarriesAPI.carries hs hl ht hl' ht'
      (fun _ => hu.eq trivial) rfl (fun _ _ => rfl)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
