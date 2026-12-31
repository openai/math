module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Tally
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.RunsValue

/-! # Tally existence and uniqueness -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

open CategoryTheory Sites Forms HeckeLFunctions Lift

variable {k : Type} [Field k] [Points k]
variable {n : ℕ} {K : Kit k} {b : Bunch K.G.Z n}
variable {D : Display k} {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]

variable (U : Setup D P) (X : D.Test) (F : Panel K b X.base.unop) (m : Metering K)
variable {U X F m}
variable [NeZero n] [Points.HeightAPI k] [Points.AccessAPI k]
variable [U.Good] [IsOrderedAddMonoid P] [IsOrderedModule ℝ P]

namespace Equipped

variable (e : Equipped U.ord X F m (U.dec X))
include e

theorem unique {t p δ δ'} (h : Tallies U X F m t p δ) (h' : Tallies U X F m t p δ') :
    δ = δ' := by
  obtain ⟨r,z,hz,w,o,rfl⟩ := h
  obtain ⟨_,z',hz',w',o',rfl⟩ := h'
  refine Deco.dsym_eq o o' ?_
  obtain ⟨a,ha,pay⟩ := e.null (r := r) (z := z-z') (w.sub w')
    (by simpa using hz.sub hz' e.valid)
  exact ⟨a,pay,ha⟩

theorem talliesWell (M : Mobile X F m (U.dec X)) : TalliesWell U X F m where
  exists' h := by
    obtain ⟨z,hz,w⟩ := h.written (setupReach U X) e.valid M
    exact ⟨_, _, z, hz, w, e.bills w hz, rfl⟩
  unique := e.unique

end Equipped
end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
