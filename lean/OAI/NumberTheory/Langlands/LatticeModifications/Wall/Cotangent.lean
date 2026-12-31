module

public import OAI.NumberTheory.Langlands.AG.GD.Coin.CoinHom
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Pane
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Upper
public import OAI.NumberTheory.Langlands.AG.Tangent.Family

/-!
# The cotangent representation

Based on the high/low corners of each panel; dual to the action on
the upper block.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open _root_.CategoryTheory AG

variable {R : Roster} (S : Shape R) (j : S.Panel)

abbrev activePane := S.pane j.1 j.2 ((S.profile j.1).step j.2).factor

def cotangent : (S.gd 1).Coin (((S.profile j.1).step j.2).UpperIdx) :=
  (S.activePane j).high.homCoin (S.activePane j).low

lemma cotangent_mat {A} (a : (S.gd 1).arr A) (r t) :
    (S.cotangent j).mat a r t =
      (S.activePane j).src.mat ((S.gd 1).inv.app a) t.1 r.1 *
      (S.activePane j).src.mat a r.2 t.2 := rfl

lemma cotangent_rank :
    (S.cotangent j).eqc.val.HasRank (((S.profile j.1).step j.2).dim) := by
  rw [← Step.card_upperIdx]
  exact (S.cotangent j).hasRank

def cotangentIso : (S.cotangent j).eqc ≅
    (EQC.dual (S.activePane j).high.asBundle).tensor (S.activePane j).low.eqc :=
  (GD.Coin.homCoinIso ..).symm ≪≫ (EQC.dualTensorIso ..).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG AG.Tangent

/-- Interface on panels; measured classes are those of the high
determinants, with no sign change. -/
def CotangentLaw : Prop :=
  ∀ {R : Roster} (S : Shape R), S.RankOne →
    ∀ {X : Space R.k} {G : GD X} {f : X ⟶ S.atlas 1}
    (g : GD.Map G (S.gd 1) f) (M : Span G)
    (h : ∀ j, wt ((S.panelLine j).pull g) ∈ M)
    (j : S.Panel),
    Block (((S.profile j.1).step j.2).dim)
      (⟨wt ((S.panelLine j).pull g), h j⟩ : M)
      ((EQC.pull g).obj (S.cotangent j).eqc)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
