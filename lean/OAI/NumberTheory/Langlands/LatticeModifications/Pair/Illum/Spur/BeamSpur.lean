module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Spur.IllumSpur
public import OAI.NumberTheory.Langlands.LatticeModifications.Coax.Strict

/-! # One-axis cuts preserve the Koszul condition -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Spur

open Probe _root_.CategoryTheory
set_option backward.isDefEq.lazyProjDelta false

lemma keeps {σ : Type} (d : σ → ℕ) (z : σ → ℚ) (i : σ) :
    Coax.Keeps (line d z i) := by
  intro ι S p k x u h hh
  cases u
  change S.null (Cube.tot ((Probe.koszul _ x () hh ⋙ line d z i) ⋙ p))
  erw [kos]
  exact k _ i hh

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Spur
