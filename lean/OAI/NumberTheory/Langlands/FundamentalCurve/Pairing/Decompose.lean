module

public import OAI.Analysis.Langlands.Square.SquareDecomp

/-! # Cost tolerances -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

open Analysis.Langlands

open Topology

/-- Exact cheap decomposition with room to raise tolerances. -/
lemma decompose_tol {E H : Type*} [AddCommGroup E] [Module ℚ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : E →+ H) (t : Square ℚ E) {c : ℝ} (h : ‖Square.mapP_rat ℝ f t‖ < c) :
    ∃ (n : ℕ) (r : Fin n → ℚ) (x : Fin n → E) (s : Fin n → ℝ),
      ∑ i, r i • Square.sq ℚ (x i) = t ∧ (∀ i, ‖f (x i)‖ < s i) ∧
      ∑ i, |(r i : ℝ)| * s i ^ 2 < c := by
  obtain ⟨n,r,x,h,hs⟩ := Square.exists_decomp_rat _ _ h
  let cost (a : ℝ) := ∑ i, ‖r i‖ * (‖f (x i)‖ + a)^2
  have hcost : Continuous cost := by unfold cost; fun_prop
  have hlow : cost 0 < c := by simpa [cost]
  obtain ⟨a,ha,ha'⟩ := ((hcost.continuousAt.eventually (gt_mem_nhds hlow)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0)) |>.and self_mem_nhdsWithin).exists
  exact ⟨n,r,x,fun i => ‖f (x i)‖ + a,h,fun _ => lt_add_of_pos_right _ ha',ha⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
