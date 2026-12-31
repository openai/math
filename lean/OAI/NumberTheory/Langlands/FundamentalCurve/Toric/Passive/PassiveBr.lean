module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Passive.DuoSp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.Sb.SbPairTensor
import OAI.NumberTheory.Langlands.LengthRanked

/-!
# Bracket laws on padded axes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open scoped Ac

namespace Passive

lemma rank_fst {R : Arith} (P : R.Bundle) :
    R.rank (⊤ : Sb P.gen).obj = P.rank := Sb.rk_top P.gen

lemma rank_pad {R : Arith} (P : R.Bundle) {X : R.G} (x : Sb X) (h : P.rank = 1) :
    R.rank ((⊤ : Sb P.gen).tensor x).obj = R.rank x.obj := by
  have hp : Ranked.rk (⊤ : Sb P.gen) = 1 := (rank_fst P).trans h
  change Ranked.rk ((⊤ : Sb P.gen).tensor x) = Ranked.rk x
  rw [Sb.rk_tensor, hp, one_mul]

variable {B : Base} [∀ v : B.R.Place, v.canSpec.Good]

theorem bracket (P : B.R.Bundle) (hr : P.rank = 1) {H : Axes B.R} {D : BrPkt H}
    (L : BrLaw (B := B) H D) : BrLaw (B := B) (H.pad P) (D.pad P) where
  rational a b q e he := by
    have h := fits_inter P P (H a).E (H b).E
    unfold BrPkt.pad duo
    rw [← h.map_lift_hom]
    exact ((P.tensor P).rational_top.tensor (L.rational a b q he)).push _ _
  rank a b q e he := by
    have hPP : (P.tensor P).rank = 1 :=
      (show _ = P.rank * P.rank from B.R.rank_tensor ..).trans (by rw [hr, one_mul])
    exact ((len B.R.G).sb_push_monic (tInterchange ..).hom_monic _).trans
      ((rank_pad (P.tensor P) _ hPP).trans (L.rank a b q he))
  rectangle a b X t u e ht hu h := by
    have k := L.rectangle a b X ht hu h
    change (.tensor ⊤ _ : Sb (P.gen ⊗ₒ (H a).E.gen)).tensor (.tensor ⊤ _) ≤ duo _ _
    rw [← duo_tensor]
    exact Mor.push_mono _ (Sb.tensor_mono le_rfl k)
  slab a b p T e t hT he ht h := by
    have k := duo_sp P (L.slab a b p T hT he ht h)
    dsimp only at k
    rw [duo_tensor, duo_tensor, Sb.top_tensor_top, Sb.top_tensor_top] at k
    exact k
  frob a b q ζ ρ t u e hρ ht hu h := by
    have k := duo_sp P ((inf_idem _).le.trans (L.frob a b q ζ hρ ht hu h))
    dsimp only at k
    rw [inf_idem, duo_tensor] at k
    exact k
  bridge a b c q p T d e t hT hd he h h' := by
    have k := trio_sp P (L.bridge a b c q p T hT hd he h h')
    dsimp only at k
    rw [trio_vu, trio_vh, trio_tail] at k
    exact k

end Passive
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
