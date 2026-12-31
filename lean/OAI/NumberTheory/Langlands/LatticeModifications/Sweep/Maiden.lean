module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Watch

/-!
# Joint cone conditions and conclusions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

/-- In Y over X: static evaluations near t on β. The quantity
`e` is the rank missed at y. We require bounds on target phases
on both sides; on source phases only on the positive (passive)
side. -/
structure Static (X : RatSlot) (w : Watch) (t : ℝ) (y : ℚ)
    {A B : X.Act} (β : A ⟶ B) (p f e h : ℝ) : Prop where
  target (u : ℚ) : |↑u - t| ≤ 7*w.r →
    X.Q.Icc (p - 2/25) (p + 2/25) ((X.Γ u).obj B)
  mass (u : ℚ) : |↑u - t| ≤ 7*w.r → X.Q.mass ((X.Γ u).obj B) ≤ h
  source (u : ℚ) : |↑u - t| ≤ 7*w.r → y ≤ u →
    X.Q.Ge (p - 2/25) ((X.Γ u).obj A)
  start : miss X.Q f ((X.Γ y).map β) ≤ e

/-- At a price: target phase ceiling, target mass, cone low tail. -/
structure Prepare {C : TriCat.{0}} (Q : Price C)
    (B K : C) (p e h : ℝ) : Prop where
  low : Q.Low (p + 11/128) B
  mass : Q.mass B ≤ h
  tail : Q.mass (Q.lower (p + 9/64) K) ≤ e

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
