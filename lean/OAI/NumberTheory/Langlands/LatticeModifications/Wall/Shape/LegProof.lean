module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Stile.Pass
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.LegSeal
public import OAI.NumberTheory.Langlands.AG.COneDet
public import OAI.NumberTheory.Langlands.AG.GD.Coin.CoinDet

/-! # Leg price via Passport -/

public noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
open AG Space Stile

variable {R : Roster} (S : Shape R)
    [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
    [ChernAPI R.k] [ProjChowAPI R.k]

variable {S} in
lemma Stile.Covers.line {E : QC (S.uTrim 1)} {ι : Type} [Fintype ι] [DecidableEq ι]
    {c : (S.gd 1).Coin ι} (w : Covers E c.eqc) (r : E.HasRank (Fintype.card ι)) :
    ∃ L : ELine (S.traffic 1), c1 L.val = chern E 1 ∧
      ∀ {l : ℕ∞} (h : S.Fits 1 l),
        (L.pull (S.runMap h)).cls = (c.line.pull (S.forgetMap h.le)).cls := by
  obtain ⟨T,⟨e⟩,t⟩ := w
  have r' : T.val.HasRank (Fintype.card ι) :=
    fun _ x => (r x).equiv (QC.appEquiv e.symm x)
  refine ⟨T.det r', (c1_det r').trans (chern_iso r'.isBundle e _), fun h => ?_⟩
  obtain ⟨f⟩ := t h
  rw [← EPic.pull_cls _ c.line, ← c.det_cls, EPic.pull_cls, EQC.pull_det, EQC.pull_det]
  exact EQC.det_congr f.symm _ _

theorem legSeal : S.LegSeal where
  line i j := by
    obtain ⟨L,e,t⟩ := (covers_cap i j).line (by
      rw [card_high]
      exact (chain.panel.quotient_rank ..).pull _)
    refine ⟨L,?_,t⟩
    rw [e, chern_pull (chain.panel.quotient_rank ..).isBundle, chain.H, ←A.pull_comp]
    rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
