module
-- OAI.NumberTheory.EllipticRank: route definitions moved to Marker.Route.
public import OAI.NumberTheory.RankCircuits.Marker.Route
public import OAI.NumberTheory.RankCircuits.Harp.Harp

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

namespace Igneous.Rack
open EC

namespace Route
variable {r : Rack} {E : Env} (u : Route r) {j : Job E}

theorem index_strike (i : r.Row) (v : r.Cols) (z : Grid j.d) (b) :
    u.index j (strikeCord (j:=j) (insertCord i v) z b) =
      strikeCord (j:=j) (insertCord (u.g i) v) z b := by
  funext ⟨k,c⟩
  have e : u.g⁻¹ k = i ↔ k = u.g i := u.g.symm_apply_eq
  rw [index_apply]
  simp only [strikeCord,insertCord,e]

theorem route_play (i : r.Row) (v : r.Cols) (f : Grid j.d → j.K) (a b : r.Actor j) :
    play (pluck (oneRow i v) f) a b =
      play (pluck (oneRow (u.g i) v) f) (u.router j a) (u.router j b) := by
  classical
  simp only [oneRow,play_recall]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [← u.router_shift _ _ (u.index_strike i v z), Equiv.apply_eq_iff_eq]

end Route
end Igneous.Rack
end OAI.NumberTheory.RankCircuits
