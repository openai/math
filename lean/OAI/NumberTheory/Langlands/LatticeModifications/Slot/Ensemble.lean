module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Canvas
public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Supply
import OAI.NumberTheory.Langlands.LatticeModifications.Slot.InterpolateTransfer
import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Slide
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.InterpolateClosure

/-!
# Supply reduces to solo and duet estimates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slot

open CategoryTheory.Langlands


open Cyc FieldSetup Scope.Quake

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} [PotentialLaw p.val] {l : S.Scope p} {a : S.QuakeShape}
variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {r : Roster R p}
  {L M : Lot S} {n : ℕ} {ε : ℝ}

lemma UnaryOK.of
    (h : ∀ {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
      [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
      (D : Vox R p C) (d : Diary p C), r.admits D d →
      Solo d D l a L n (ε / 2 * L.dose)) :
    UnaryOK r l a L n ε := by
  intro C _ _ _ _ _ _ _ _ D d hd y hy t dc e
  simpa only [← mul_assoc (2 : ℝ) (ε / 2), mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    using Solo.unary e (h D d hd) slideAPI deformLaw hy

lemma BinaryOK.of
    (h : ∀ {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
      [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
      (D : Vox R p C) (d : Diary p C), r.admits D d →
      Duet d D l a L M n (ε / 2 * (L.dose * M.dose))) :
    BinaryOK r l a L M n ε := by
  intro ho C _ _ _ _ _ _ _ _ D d hd y hy t dc e
  simpa only [← mul_assoc (2 : ℝ) (ε / 2), mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    using Duet.binary e (h D d hd) slideAPI deformLaw ho hy

end OAI.NumberTheory.Langlands.LatticeModifications.Slot
