module

public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.AFBasic

/-!
# Rank distance between graphs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard
open scoped Ac
variable {C : Ac} [Abel C] [Measured C] {X Y : C}

theorem gap_graph (f g : Mor X Y) :
    gap f.graph g.graph = (len C).rk (f - g) := by
  have : (bip.lift (aid X) f).pull g.graph = (f-g).pull ⊥ := by
    ext x
    rw [Mor.mem_pull, Mor.mem_graph]
    simp [sub_eq_zero]
    exact eq_comm
  rw [← bip.range_graph, ← Mor.push_top, Mor.gap_gc, this,
    ← Mor.gap_gc, Mor.push_top, gap, inf_bot_eq, Sb.rk_bot, sub_zero]
  rfl

theorem dist_graph (f g : Mor X Y) :
    dist f.graph g.graph = 2 * (len C).rk (f - g) := by
  rw [dist_eq_rdist, rdist, gap_graph, gap_graph, ← neg_sub f g, Length.rk_neg, two_mul]
