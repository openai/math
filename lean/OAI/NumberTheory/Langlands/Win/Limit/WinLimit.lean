module

public import OAI.NumberTheory.Langlands.Win.Clock.WinClock
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.RankLimit

/-!
# Rank-compatible limits of windows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Win

variable {I : Type} {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
  {D : Ac.{0}} [Abel D] [Measured D]

/-- Window limit. On all standard windows we have a lattice map preserving rank
in the limit up to scale. Surjectivity is not required. -/
structure Limit (U : UFrame I) (X : ∀ i, Win (C i)) (k : I → ℝ) (Y : Win D) where
  seg (a b : ℝ) : RankLimit U (fun i => Sb (X i a b)) k (Sb (Y a b))
  push_seg : ∀ {a b d e}, a ≤ d → b ≤ e → ∀ V,
    (Y.ch a b d e).push (seg a b V) = seg d e (fun i => ((X i).ch a b d e).push (V i))
  pull_seg : ∀ {a b d e}, a ≤ d → b ≤ e → ∀ V,
    (Y.ch a b d e).pull (seg d e V) = seg a b (fun i => ((X i).ch a b d e).pull (V i))

/-- Compatibility with shifts. -/
def Limit.Clocks {U : UFrame I} {X : ∀ i, Win (C i)} {k : I → ℝ} {Y : Win D}
    (L : Limit U X k Y) (c : ∀ i, Clock (X i)) (p : Clock Y) : Prop :=
  ∀ s {a b} V, p.move s (L.seg a b V) = L.seg _ _ (fun i => (c i).move s (V i))

end OAI.NumberTheory.Langlands.Win
