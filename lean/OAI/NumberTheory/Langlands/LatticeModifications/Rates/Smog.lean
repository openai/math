module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.CoatTest

/-!
# Kernel comparison for an arithmetic mask

At the window, compare the bank kernel with the echo cuts, taking
those cuts from the generic fiber to the window *individually*.
A priori kernels can come from a different arithmetic construction.

This way deep coverage only needs the kernel to contain the prescribed
cut, and pricing only needs the kernel to be contained in the sum.
No independence assumption or commutation at this interface.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open CategoryTheory.Langlands
open Real
open scoped Ac

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C]
  [Measured C] [LengthComplete C]
  {K : LabelKit} {A : RateAtlas K} {p : Nat.Primes}
  (D : Vox A p C)

variable {L : Lab K}

/-- Generic echo cut at the indicated loss below energy E.
Score has variance E/r. Threshold (not divided by r) is E−w.
Thus target rarity exp(−r*E/2) for loss 0. -/
def pruning (y : Echo D.geo L) (E w : ℝ) : D.cuts L :=
  (D.score y).ge (E - w)

/-- Margin for coverage/price kernel tests. -/
def netFog (m : Micro) (B E : ℝ) : ℝ :=
  exp (-workerClock m * (E/2 + 1/B^20))

omit [GenericKit.{0}] in
lemma netFog_pos (m : Micro) (B E : ℝ) : 0 < netFog m B E := exp_pos _

positivity_by netFog _ _ _ using netFog_pos

/-- Credit coverage against kernel k. Only one detector needed at a time. -/
def Hides (m : Micro) (B u H E : ℝ) (k : D.cuts L)
    (x : Echo D.geo L) (l : ℝ) : Prop :=
  l ≤ 0 ∨ ∃ (y : Echo D.geo L) (w : ℝ), y.energy m = E ∧
    Rings m B u x y w l ∧
    gap (genRed H (pruning D y E w)) (genRed H k) ≤ H * netFog m B E

def forest (H E : ℝ) (n : Net D.geo L) : Sb (win H (D.wire L)) :=
  Finset.univ.sup fun i => genRed H (pruning D (n.ray i) E (n.loss i))

/-- The kernel may be smaller than the detector sum; larger only by fog. -/
def Haze (m : Micro) (B H E : ℝ) (k : D.cuts L) (n : Net D.geo L) : Prop :=
  gap (genRed H k) (forest D H E n) ≤ H * netFog m B E

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
