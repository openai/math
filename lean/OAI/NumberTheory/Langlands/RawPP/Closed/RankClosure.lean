module

public import OAI.NumberTheory.Langlands.PPLengthBasic
public import OAI.NumberTheory.Langlands.RankPP.Ranked
import OAI.NumberTheory.Langlands.RankPP.RankLip
import OAI.NumberTheory.Langlands.RankedLimit
import Mathlib.Topology.MetricSpace.Isometry

/-! Closing a PP subsystem in the rank metric. -/

public section

namespace OAI.NumberTheory.Langlands.RawPP.Closed

variable {C : Ac} {S : RankPP C} (U : S.Closed)

abbrev rankIncl : U.rankPP.Hom S.toRawPP := U.incl

theorem range_rankIncl (X) :
    Set.range (U.rankIncl.app (X := X)) = {p | U.mem p} := by
  ext p
  constructor
  · rintro ⟨⟨_, h⟩, rfl⟩; exact h
  · intro h; exact ⟨⟨p, h⟩, rfl⟩

theorem dist_rankIncl {X} (p q : U.rankPP.pred X) :
    dist (U.rankIncl p) (U.rankIncl q) = dist p q := by
  rw [S.dist_eq, U.rankPP.dist_eq]
  rfl

theorem complete_of_closed [S.Complete]
    (h : ∀ X, IsClosed {p : S.pred X | U.mem p}) :
    U.rankPP.Complete where
  completeSpace X := by
    have hi : Isometry (U.rankIncl.app (X := X)) := .of_dist_eq (U.dist_rankIncl)
    rw [completeSpace_iff_isComplete_range hi.isUniformInducing, U.range_rankIncl]
    exact (h X).isComplete

def rankClosure : S.Closed where
  mem p := p ∈ closure {q | U.mem q}
  top := subset_closure U.top
  bot := subset_closure U.bot
  sup hp hq := map_mem_closure₂ (f := (· ⊔ ·)) lipschitz_rk_sup.continuous hp hq
    (fun _ ha _ hb => U.sup ha hb)
  inf hp hq := map_mem_closure₂ (f := (· ⊓ ·)) lipschitz_rk_inf.continuous hp hq
    (fun _ ha _ hb => U.inf ha hb)
  map f _ h := map_mem_closure (S.continuous_map f) h (fun _ ha => U.map f ha)
  pre f _ h := map_mem_closure (S.continuous_pre f) h (fun _ ha => U.pre f ha)

theorem mem_rankClosure {X} (p : S.pred X) :
    U.rankClosure.mem p ↔ p ∈ closure {q | U.mem q} := Iff.rfl

theorem rankClosure_complete [S.Complete] :
    U.rankClosure.rankPP.Complete :=
  complete_of_closed U.rankClosure (fun _ => isClosed_closure)

theorem denseRange_rankIncl_iff (X) :
    DenseRange (U.rankIncl.app (X := X)) ↔ ∀ p : S.pred X, U.rankClosure.mem p := by
  rw [DenseRange, U.range_rankIncl]
  rfl

end OAI.NumberTheory.Langlands.RawPP.Closed
