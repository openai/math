module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Chip
public import OAI.NumberTheory.Langlands.AG.RangeAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Detect.WetPaint
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RainDrops
import OAI.NumberTheory.Langlands.AG.Affine
import OAI.NumberTheory.Langlands.AG.Swatch

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Rain

variable {R : Roster} {S : Shape R}


theorem rainGlass (R : Roster) [RangeAPI R.k]
    (qp : ∀ (S : Shape R) (n : ℕ), PerfectQP (S.atlas n)) :
    ColorAPI R where
  clear {S l Z f} hf P := by
    have := rainFlicker R
    have m := hf.finiteMap.affine.isColorable
    exact
      { colorable := m
        colors := fun α _ =>
          let h := RangeAPI.colors hf (qp S l) α
          ⟨h.1, fun _ _ e => (h.2 e).etale⟩
        palette := fun α _ =>
          let h := RangeAPI.palette hf (qp S l) α
          ⟨h.1, fun _ _ e => (h.2 e).etale⟩
        law := fun e => e.law hf m }

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
