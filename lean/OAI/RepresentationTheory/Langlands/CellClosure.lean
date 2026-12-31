module

public import OAI.NumberTheory.Langlands.ArchIndCell
import OAI.NumberTheory.Langlands.CellProof
import OAI.RepresentationTheory.Langlands.CoreClosure
import OAI.RepresentationTheory.Langlands.RegularClosure
import OAI.NumberTheory.Langlands.Blocks.LU
import OAI.NumberTheory.Langlands.UnipMeasure

namespace OAI.RepresentationTheory.Langlands

open NumberTheory.Langlands

public theorem hasArchCell : HasArchCell where
  toHasArchInd := hasArchInd
  cellProps s K _ _ _ := by
    let := hasArchInd
    let := hasLowerRegular
    exact (s.lower_regular K).cellProps s.lu_isOpenEmbedding (fun μ _ => s.ae_mem_range_lu μ)

end OAI.RepresentationTheory.Langlands
