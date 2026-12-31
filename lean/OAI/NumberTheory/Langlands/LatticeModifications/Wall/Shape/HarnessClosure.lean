module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TagProof
public import OAI.NumberTheory.Langlands.LatticeModifications.PackFeeProof
public import OAI.NumberTheory.Langlands.LatticeModifications.Cable.BackBill
public import OAI.NumberTheory.Langlands.LatticeModifications.Paying
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Mint
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Shop.ShopMachine

/-!
# Shop realization

Apply the vein minting contract to the packed machine.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
open _root_.CategoryTheory AG Space Cable
open scoped TensorProduct

variable {R : Roster} {S : Shape R}

private lemma rat_deskPrice (i : R.I) {a} (d : (S.profile i).Desk a) :
    RealCoeff.ratIn (S.deskPrice i d) = S.deskClass i d := by
  rw [deskPrice, Profile.map_sticker _ _ _ (Fact.out : R.p.Prime).one_lt, deskClass]
  congr 1
  funext j
  rw [Function.comp_apply, panelPrice, RealCoeff.ratIn_tmul, one_smul]
  rfl

private lemma pull_rat {X Y : Space R.k} {G : GD X} {H : GD Y} {f : X ⟶ Y}
    (F : G.Map H f) (c : ℚ ⊗[ℤ] EPic H) :
    RealCoeff.ratIn (EPic.pullQ F c) = EPicR.pull F (RealCoeff.ratIn c) :=
  RealCoeff.ratIn_baseChange (EPic.pull F) c

public theorem shopAPI (R : Roster) [RelPicAPI R.p R.k] [PanelBillAPI R]
    (h : MintAPI R) : ShopAPI R where
  sell := by
    let : PackFeeAPI R.p R.k := packFeeAPI
    let : BackAPI R.p R.k := backAPI
    intro S X G _ _ D b ℓ m n f F i a d s r t
    let z := s.machine t.perm r
    have bound : Mint.Bound z ℓ (D * (m + S.thickness i + m)) :=
      fun _ _ => s.tether _ _
    have bill : Mint.billed z = EPic.pullQ (canopy.downMap F) (s.tab t.level_one) := by
      rw [← s.bill t.perm r t.pos.ne' _, Cable.bill, Pass.fee, Fintype.sum_unique]
      rfl
    obtain ⟨v, hv, horiz, mat⟩ :=
      h z _ (le_trans (by omega) t.breadth) t.pow (le_trans (by omega) t.level) bound bill
    have pair {A : R.Alg} [PerfectRing A R.p] (x : X A) (y : S.atlas ⊤ A)
        (e : f.app x = (S.forget le_top).app y) :
        s.wallet D r x y = Mint.pair z ⟨(x, y), e⟩ := by
      erw [Mint.pair, show z = s.machine t.perm r from rfl, Shop.T_machine]
      rfl
    refine ⟨v, t.level_one, hv, ?_, s.bounded D, ?_, ?_, ?_⟩
    · rw [horiz, Shop.tab, map_sub, pull_rat, pull_rat, rat_deskPrice, RealCoeff.ratIn_tmul,
        one_smul]
    · intro A _ x y e
      rw [pair x y e]
      exact mat.margin _
    · intro A _ _ ha x y e
      let := ha.toField
      rw [pair x y e]
      exact mat.sig (K := A) _
    · intro A _ _ x y e
      rw [pair x y e]
      exact mat.price A _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
