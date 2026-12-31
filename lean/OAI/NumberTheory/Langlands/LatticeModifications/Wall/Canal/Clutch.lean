module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.Light
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Portrait

/-!
# Screen separation by probes as needed in crossings.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Space Filter

/-- Finite menu of low probe dyes (each paired with a high)
and invariant tests separates an arbitrary screen reading. -/
class Clutch (R : Roster) [ReelBase R] [Subsingleton R.I] : Prop where
  separates {S : Shape R} {O : Layer S} {D : Setting R}
      (hO : O.Valid) (hp : D.Portrait) (p : Reading D O) (i : R.I) :
    ∃ a, ∀ᶠ q : Eon in atTop, ∀ (lo : q.Valid S a) (b t : ℕ),
    q.t ≤ t → ∀ δ : ℤ,
    ∃ (ι : Type) (_ : Finite ι) (x y : ι → D.Dye Unit)
      (κ : Type) (_ : Finite κ) (f : κ → D.Stone → Bool),
      (∀ j, lo.Clear (x j) ∧ (y j).Clear (R.keystone t) (R.border b) ∧
        (y j).Reads 1 δ some (x j) (R.keystone q.t)) ∧
      (∀ k, Continuous (f k) ∧ ∀ (j : R.JAllᵐᵒᵖ) d, f k (j • d) = f k d) ∧
      (∀ (u : Inspector S (CommAlgCat.of R.k R.k)) (d e),
        (∀ j, (lo.light i (x j)).pick u d = (lo.light i (x j)).pick u e) →
        (∀ k, f k d = f k e) → p.pick u d = p.pick u e)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
