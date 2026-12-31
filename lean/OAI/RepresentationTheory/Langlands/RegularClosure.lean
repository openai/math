module

public import OAI.NumberTheory.Langlands.ArchIndRegular
import OAI.NumberTheory.Langlands.Blocks.MatrixGroupLower
import OAI.NumberTheory.Langlands.ParabolicHaar
import OAI.NumberTheory.Langlands.Unimodular
import OAI.NumberTheory.Langlands.LocalIwasawa
import OAI.NumberTheory.Langlands.LocalScale

namespace OAI.RepresentationTheory.Langlands

open NumberTheory.Langlands

/-- Geometry of lower parabolic induction (all blocks). -/
public theorem hasLowerRegular : HasLowerRegular where
  lower_regular s K _ _ _ := {
    emb := s.isClosed_lower.isClosedEmbedding_subtypeVal
    proj := s.continuous_lowerProj
    half := ((s.continuous_delta.comp s.continuous_lowerProj).sqrt.inv₀
      (fun _ => (Real.sqrt_pos_of_pos (s.delta_pos _)).ne'))
    half_pos := fun _ => inv_pos.mpr (Real.sqrt_pos_of_pos (s.delta_pos _))
    compact := inferInstanceAs (CompactSpace (MGL.maxK _ K))
    factorization := s.iwasawa_lower
    split := ⟨⟨s.lowerBlock, s.continuous_lowerBlock⟩, s.lowerProj_lowerBlock⟩
    unimodular := inferInstance
    normalized := fun p => by
      rw [Blocks.lowerSpec_half, inv_pow, Real.sq_sqrt (s.delta_pos _).le,
        s.modularCharacter_lower]
  }

end OAI.RepresentationTheory.Langlands
