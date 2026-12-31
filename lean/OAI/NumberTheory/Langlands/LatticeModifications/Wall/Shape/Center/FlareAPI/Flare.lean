module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Shipping
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch.Tells.Beacon

/-! # Lighting the latch -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R}

variable (R) [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
    [ChartChow R.k] [Good (pt R.k)]

class FlareAPI : Prop where
  spark {S : Shape R} (c : S.Center) (l₀ : ℕ) (T : Trait S) (n : ℕ+) : T.Clips n →
    ∃ (L : c.Latch T n) (h : S.Fits 1 L.level) (I : L.cloak.Hinge)
      (ι : Type) (_ : Finite ι), l₀ ≤ L.level ∧ L.Tells ∧
      Nonempty (c.Pharos h I ι) ∧ Pilot I ∧ Nonempty (Cloak.Daylight I c.a.dim)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

