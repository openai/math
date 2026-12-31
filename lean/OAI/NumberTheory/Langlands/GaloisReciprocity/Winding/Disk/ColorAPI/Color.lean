module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.Well
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.Sheet
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.DiskAPI

/-!
# Passive arithmetic input
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk

open ArithmeticGeometry.Langlands

open ArithmeticIntersections Arith Meters

class ColorAPI : Prop where
  shade {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ : ZpMatRep ℓ (AbsGal ℚ) ι) (hρ : Interpolable ρ) :
    ∃ c : ℝ, 0 < c ∧ ∀ [HaveSun] [EvalRank]
      {B : Base} [B.Regular] [B.R.Full] {T : PlaceTower}
      {N : Sky finiteKit B.R} {G : GLift N} {M : Sky.Screen B N (Physical.script T)},
      G.Good → M.Valid Set.univ Physical.rate 1 →
      ∀ {p K m t L D E A}, Safe ρ c p K m t L D E A →
        ∀ (e : (B.prime p).Eval) {C : Crown p K.G}, SheetLight C →
          let Y := G.row 1 (D.prod E).lab
          let y : e.Total Y := ⟨seatEval G M e ℓ m t D E⟩
          ∀ (Q : Prism Y.bdl.Cut y) {I : RowInk e Y},
            ((B.prime p).canSpec.prismEval e Y).Rebases Q →
            Wet (M.mark G Physical.stencil) I →
            ∃ d, Shade C I y (tones Y.bdl Q (plot G D E A)) L d

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk
