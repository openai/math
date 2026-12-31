module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Ready
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Strait
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley

/-! Geometry of a twin trolley station. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

open _root_.CategoryTheory Supply PIT Emission Cuisine DG Stereo


/-- Strict width dose. Definitional copy of Cache.Open (separate for ABI). -/
abbrev spread {F} (b : Tide.Bay F) (q : Qty) :=
  b.Wide q ∧ ∀ a ∈ F, 0 < q a

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {t : Twin} {m : S.Records}
    [Serre.Available.{0}]
    {h : Perch x U t.fx t.fy m} {M : Type}

/-- Stove and pane venue: axial domains per twin, eligible station and satellite. -/
structure Market (p : x.Buttons) (s : ℕ → ℕ) (σ : Tide.Strait t) (c : Trolley h M) : Prop where
  valid : h.ValidAt p s
  ready : Tide.Ready U p s t m
  sound : σ.Sound
  eligible : c.Eligible
  lx : c.lx = spread σ.left
  ly : c.ly = spread σ.right

abbrev Free [GeneralizedBooleanAlgebra M] (σ : Tide.Strait t) (c : Trolley h M) :=
  Recipe.Good (m.station U t.face) c.recipe σ.Wide

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane
