module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Mixer
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Return

/-!
# Archimedean arc walls
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open ArithmeticIntersections.Toric (DyadRoot)

variable {R : Arith} [Coherent R] {k : ℕ}

/-- Archipelago, and orientations on the k-grid. -/
structure Reef (R : Arith) (k : ℕ) where
  I : Type
  [fin : Fintype I]
  p : I → R.Place
  sum : (∑ i, (p i).weight) = 1
  pair : Pairwise fun i j => (p i).Coprime (p j)
  pos : I → (DyadRoot.grid k →* ℂ)
  inj (i) : Function.Injective (pos i)

attribute [instance] Reef.fin

def spray (A t b : ℝ) := t*b + A*Real.exp (-b)

/-- Walls localizing all jets at once. Require m positive and enough width. -/
def Reef.Good (s : Reef R k) (H : Axes R) :=
  ∀ (A : ℝ) (m : ℕ), 0 < m → 2 * (m:ℝ) ≤ A →
    ∃ (w : ∀ i, Wall (s.p i) (H A).E)
      (center : ∀ i, (w i).Block → ℂ),
      (∀ i, A - 2*(m:ℝ) ≤ (w i).mass) ∧
      ∀ (z : DyadRoot.grid k) (t b : ℝ),
         0 ≤ t → t ≤ A → 0 ≤ b → m * Real.exp (-b) ≤ 1/1000 →
         Loads w (fun i r => dist (s.pos i z) (center i r) ≤ 1000 / m)
           ((H A).pkt (.ofDyad z.1) t) (spray A t b)

def ArcWalls (H : Axes R) := ∀ k, ∃ s : Reef R k, s.Good H

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
