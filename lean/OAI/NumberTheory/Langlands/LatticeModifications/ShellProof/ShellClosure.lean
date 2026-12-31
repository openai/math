module

import OAI.NumberTheory.Langlands.LatticeModifications.ShellProof.Activate
public import OAI.NumberTheory.Langlands.LatticeModifications.Length
public import OAI.NumberTheory.Langlands.LatticeModifications.Fat
public import OAI.NumberTheory.Langlands.LatticeModifications.Keen
import OAI.NumberTheory.Langlands.LatticeModifications.ShellProof.Test
import OAI.NumberTheory.Langlands.LatticeModifications.ShellProof.FatProof
import OAI.NumberTheory.Langlands.LatticeModifications.WarpProof
import OAI.NumberTheory.Langlands.Digit.Closure
import OAI.NumberTheory.Langlands.Fr.FramedClosure
import OAI.NumberTheory.Langlands.EN.EmitterClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.BandClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.PatchClosure

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.ShellProof
open Compression

attribute [local instance]
  Digit.api Fr.api EN.emPaddingTheorem bandClass patchAPI

theorem ripeAPI : RipeAPI := by
  exact ripeProof

theorem fatAPI : FatAPI := by
  exact fatProof

theorem shellBaseAPI : ShellBaseAPI := by
  exact baseProof

theorem playedAPI : PlayedAPI := by
  have := shellBaseAPI
  exact ⟨fun _ _ _ _ _ _ _ k => playProof k⟩

theorem gaugeRefineAPI : GaugeRefineAPI := by
  have := shellBaseAPI
  constructor
  intro p ι _ _ H P w k E F N N' t ht h j d ha hg hb hs hs'
  exact gauge k ht h j hg hb ⟨ha,hs,hs'⟩

theorem shellAPI : ShellAPI := by
  have : Deps := ⟨Digit.api,bandClass,shellBaseAPI,EN.emPaddingTheorem,patchAPI,
    fun _ _ => inferInstance⟩
  exact shellProof

theorem warpSharpAPI : WarpSharpAPI := by
  have := shellAPI
  exact warpSharpAPI_of_extract fun h => ReadAPI.extract_ok h.good

theorem warpAPI : WarpAPI := by
  exact warpSharpAPI.warpAPI

end OAI.NumberTheory.Langlands.LatticeModifications.ShellProof
