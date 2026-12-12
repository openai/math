module

public import OAI.NumberTheory.Transcendence.Lefschetz.StiffGeometry
import OAI.NumberTheory.Transcendence.Lefschetz.SNCChart
import OAI.NumberTheory.Transcendence.Geo.An.Proper

/-! # Proof of the analytic movements interface -/

open AlgebraicGeometry CategoryTheory Set Filter

namespace OAI.NumberTheory.Transcendence.Betti

public theorem AnalyticMoves.assemblyStep : AnalyticMoves where
  canMove {X S f ι D x} h P := by
    obtain ⟨n, e, hx, f_eq, support⟩ := h.exists_ptChart
    refine CanMove.of_prod_left e.toOpenPartialHomeomorph hx
      {z | P (fun i ↦ ∃ hi : x.support ∈ (D i).support, z.1 ⟨i, hi⟩ = 0)} ?_
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact ⟨f_eq y, Iff.of_eq (congrArg P
      (funext (fun i ↦ propext (support y hy i).symm)))⟩

public theorem StiffGeometry.assemblyStep [AnalyticMoves] [StiffTopology] : StiffGeometry where
  proper f _ := f.isProperMap_pt

end OAI.NumberTheory.Transcendence.Betti
