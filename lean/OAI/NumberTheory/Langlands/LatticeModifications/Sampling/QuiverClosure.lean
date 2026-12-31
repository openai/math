module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Quiver
import OAI.NumberTheory.Langlands.AG.UltraClosure

/-! # Finite-chart tube sufficiency -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall

public theorem clings_bank
    {R : Roster} {S : Shape R} {O : Layer S}
    {F : FieldOver R.toGround} {σ : Type}
    (Y : Deck O σ) (hx : Charted Y.space) (s : Y.special.gd.Pixel)
    (Z : Set (Y.space F.ring))
    (bank : Finset (Crossbow (ptMap Y.spIncl '' s.set)))
    {c : ℝ} (hc : c < 1)
    (covered : Z ⊆ ⋃ j ∈ bank, j.zone c) :
    Y.Clings Z s := by
  have := ultraChartedTheorem R.k
  intro A
  exact tube_finite (G := R.toGround) bank _ (fun j _ => j.tube hx hc) covered

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
