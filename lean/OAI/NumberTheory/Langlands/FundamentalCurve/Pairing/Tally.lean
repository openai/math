module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Runs
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.DSym
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup

/-! # The valuation symbol of an aligned pair -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

open CategoryTheory Sites Forms HeckeLFunctions Lift

variable {k : Type} [Field k] [Points k]
variable {n : ℕ} {K : Kit k} {b : Bunch K.G.Z n}
variable {D : Display k} {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]

variable (U : Setup D P) (X : D.Test) (F : Panel K b X.base.unop) (m : Metering K)

/-- Valuation relation on a panel. -/
def Tallies (t : K.T n) (p : P) (δ : (U.dec X).DSym) : Prop :=
  ∃ (r : Reach U.ord X (U.dec X)) (z : (U.dec X).DSeq),
    Runs F m r t p z ∧ F.Written (U.dec X) z ∧ (U.dec X).DOk z ∧ (U.dec X).dsym z = δ

/-- Properties for valuation on charts with movement. For secondary charts,
used only for comparison, uniqueness alone suffices. -/
structure TalliesWell : Prop where
  exists' {t p} : Aligned U.ord X F m t p → ∃ δ, Tallies U X F m t p δ
  unique {t p δ δ'} : Tallies U X F m t p δ → Tallies U X F m t p δ' → δ = δ'

variable [U.Good]

omit [Points k] in
lemma setupReach : Reach U.ord X (U.dec X) := fun s => U.access s X

namespace Tallies

theorem zero : Tallies U X F m 0 0 0 :=
  ⟨setupReach U X,0,Runs.zero,.zero,.zero,Deco.dsym_zero _⟩

variable [IsOrderedAddMonoid P] [IsOrderedModule ℝ P]
variable {U X F m}
variable {t t' : K.T n} {p p' : P} {δ δ' : (U.dec X).DSym}

theorem aligned (h : Tallies U X F m t p δ) : Aligned U.ord X F m t p := by
  obtain ⟨_,_,hz,_⟩ := h
  exact hz.aligned

theorem add [NeZero n] (h : Tallies U X F m t p δ) (h' : Tallies U X F m t' p' δ')
    (v : m.Valid) : Tallies U X F m (t+t') (p+p') (δ+δ') := by
  obtain ⟨r,z,hz,w,o,rfl⟩ := h
  obtain ⟨_,z',hz',w',o',rfl⟩ := h'
  exact ⟨r,z+z',hz.add hz' v,w.add w',o.add o',Deco.dsym_add o o'⟩

theorem smul (h : Tallies U X F m t p δ) (a : ℝ) :
    Tallies U X F m (a • t) (a • p) (a • δ) := by
  obtain ⟨r,z,hz,w,⟨e,o⟩,rfl⟩ := h
  obtain ⟨q,hq⟩ := exists_fast a e
  exact ⟨r,_,hz.smul hq.1,w.smul q,o.ok.scale q,Deco.dsym_fast o hq⟩

end Tallies
end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
