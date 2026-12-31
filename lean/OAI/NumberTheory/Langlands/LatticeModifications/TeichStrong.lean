module

public import OAI.NumberTheory.Langlands.LatticeModifications.Quill
import OAI.NumberTheory.Langlands.LatticeModifications.ComposeLaws

/-! Digit calibration implies strength of the digit orientation. -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.teich
open AG Space
open isoJet hiding pt

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
    (n : ℕ) (E : Type) [Finite E] [ChowBM k] [Biv (Space k)] [Orientation k]
    [JetOrientation p k n E] [JetOrientationLaws p k n E]
    [JetDigitIso p k n E] [JetDigitLaw p k n E]

lemma strong (l : ℕ) : (teich.orient p k n E l).Strong (-jetDim n E l : ℤ) := by
  let P : isoBundle.Pen l (latSpace.stdHom p k n E) (latSpace.stdHom ..) :=
    ⟨latSpace.stdHom .. ≫ isoJet.refl .., latSpace.stdHom .. ≫ isoJet.refl ..,
     by simp, by simp; rfl, by simp; rfl, by simp⟩
  rw [← P.quill_orient]
  exact (JetOrientationLaws.strong _).base _

lemma good [Good (pt k)] (l : ℕ) : Good (teich p k n E l) :=
  (strong p k n E l).rep (.id_horiz _)

end OAI.NumberTheory.Langlands.LatticeModifications.teich

