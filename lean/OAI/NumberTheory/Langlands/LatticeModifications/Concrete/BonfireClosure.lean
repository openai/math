module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.CrossingWall
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.CanalClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Bonfire
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.BonfireClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure

/-! Tide supply for an actual crossing -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete

open Wall Canal

theorem canalBonfire {R : Roster} [Subsingleton R.I] {S : Shape R} {r : S.Rattle}
    {A : Ordnance S} (body : A.Body) {o : r.Spark A} (v : o.Valid) :
    ∃ F : r.Flame A, F.Ok ∧ ∀ B : Ordnance r.dst, r.Match A B → Tide F B := by
  have := Closure.bonfireAPI R
  have := AG.chartedAPI R.k
  have := (canalAssembly R).1
  obtain ⟨b⟩ := BonfireAPI.exists_bonfire r A body o v
  exact ⟨_, b.ok, fun _ => bonfire_tide b⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
