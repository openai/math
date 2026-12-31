module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Tiles
import OAI.NumberTheory.Langlands.ED.Width.WidthCone

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open ED

def tollSize (d n : ℕ) : Width (Stamp d) := scale n (bulk d + bulk d)

theorem bulk_nonneg (d : ℕ) : (bulk d).Nonneg :=
  Width.positive_one.nonneg.smul (by norm_num)

theorem toll_nonneg (d n : ℕ) : (tollSize d n).Nonneg :=
  scale_nonneg _ ((bulk_nonneg d).add (bulk_nonneg d))

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
