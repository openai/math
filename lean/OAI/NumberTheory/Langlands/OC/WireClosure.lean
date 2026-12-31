module

public import OAI.NumberTheory.Langlands.OCGlobal
import OAI.NumberTheory.Langlands.OC.RealizationRank
import OAI.NumberTheory.Langlands.OC.RealizationHeight

/-!
# Global wire laws
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

theorem wireAPI : WireAPI where
  neutral_wire := Data.Good.obj_neutral
  rank_wire := Data.Good.obj_rank
  all_ranks := Data.Good.neutral_all_ranks
  height := Data.Good.graph_bound_map
  bip_iso h A B g := ⟨_,h.bipComparison_fst A B g,h.bipComparison_snd A B g⟩

end OAI.NumberTheory.Langlands.OC
