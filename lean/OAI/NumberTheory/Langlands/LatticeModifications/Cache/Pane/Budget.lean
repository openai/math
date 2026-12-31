module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Revenue
import OAI.NumberTheory.Langlands.LatticeModifications.Existence
import OAI.NumberTheory.Langlands.LatticeModifications.AssemblyTower
import OAI.NumberTheory.Langlands.ULPlan.Complete
import OAI.NumberTheory.Langlands.CatClimb

/-! Fiscal budget by length saturation. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

open _root_.CategoryTheory Supply PIT Emission Cuisine DG Stereo


private theorem deep [Serre.Available.{0}] {I : Type} (U : UFrame I)
    [U.CI] (H : I → Heart) : Deep (Heart.step U H) := by
  have : LengthComplete (Heart.step U H).C :=
    inferInstanceAs (LengthComplete (Heart.plan U H).cat)
  exact ⟨this,fun r Ω => collect_spec ((r.captures Ω).exists_assembly
    (U.ranked_climb fun i => (H i).C) fun _ => trivial)⟩

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {t : Twin} {m : S.Records}
    [Serre.Available.{0}]
    {h : Perch x U t.fx t.fy m} {M : Type} [GeneralizedBooleanAlgebra M]
    {σ : Tide.Strait t} {c : Trolley h M} {p : x.Buttons} {s : ℕ → ℕ} {fee : Qty → M → ℝ}

theorem Market.budget (k : Market p s σ c) (free : Free σ c fee) : Fiscal σ c fee := by
  have : U.CI := ⟨_,k.valid.gx.choose_spec.decks.growing⟩
  exact k.fiscal free (deep U _)

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

