module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Scale
public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Physics
import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Piece.Weight

/-!
# Activation of one-cell test via retained rank comparison
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass

theorem Balance.proved [Physics] : Balance where
  read {N} _ {w S d T R r c vol e v A z x} he s p := by
    rcases z.G.eq_empty_or_nonempty with g | g
    · exact p.read_plain s he g (Physics.plain s.installation g p.fit)
    · exact p.read_fee s he g fun j => Physics.lower s.installation j p.fit

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass
