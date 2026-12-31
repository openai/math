module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.GraphRat
import OAI.NumberTheory.Langlands.LScalar
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Domain
public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowAPI
import OAI.NumberTheory.Langlands.LWireBasic

/-!
# Conveying reel projections onto wires
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open ArithmeticIntersections Arith
open scoped Ac

open Tower Shadow

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (L : T.Level)

/-- A camera sees a horizontal bundle on a word by means of a rational
isomorphism to its wire. -/
structure Camera (X : L.H.Bundle) (w : B.pool.Word) where
  arrow : IsoA X.gen (L.wire w.baseObj).gen
  rat : X.Rat _ arrow.hom

namespace Camera

variable {L} {X Y : L.H.Bundle} {w v : B.pool.Word}
variable (A : Camera L X w)


def showOnWire (p : Mor X.gen X.gen) :=
  A.arrow.inv ≫ₐ p ≫ₐ A.arrow.hom

def see (p : Mor X.gen X.gen) : B.model.R :=
  B.put w (L.liftArrow (A.showOnWire p))
def move (p : B.pool.Move) : Camera L X (w.move p) := ⟨A.arrow,A.rat⟩

@[no_expose] def pair (C : Camera L Y v) h : Camera L (X.tensor Y) (w.pair v h) :=
  let i := (L.horiz false).F.mul w.baseObj v.baseObj
  ⟨(A.arrow.tensor C.arrow).trans (L.H.gen.iso i),
   (A.rat.tensor C.rat).seq (Bundle.rat_map _ _ _)⟩

@[no_expose] def advance (z : L.Z) : Camera L ((L.D.translate false z).bundle X) w :=
  let m := L.D.translate false z
  ⟨(m.g.iso A.arrow).trans (m.giso w.baseObj),
   (m.rat A.rat).seq (Bundle.rat_map _ _ _)⟩
variable [SecondCountableTopology T.K] [L.CoreScores]

theorem see_move (p q) :
    (A.move p).see q = B.model.move p (A.see q) :=
  (L.frame_good.move ..).symm

theorem see_aid : A.see (aid _) = 1 := by
  rw [see,showOnWire,Mor.aid_seq,IsoA.inv_hom,L.liftArrow_aid]
  exact L.frame_good.aid _

theorem see_add (p q) : A.see (p+q) = A.see p + A.see q := by
  rw [see,showOnWire,Mor.add_seq,Mor.seq_add,L.liftArrow_add]
  exact L.frame_good.add ..

theorem see_zero : A.see 0 = 0 :=
  (add_eq_left.mp ((A.see_add 0 0).symm.trans (by rw [add_zero])))

theorem see_sub (p q) : A.see (p-q) = A.see p - A.see q :=
  eq_sub_of_add_eq ((A.see_add ..).symm.trans (by rw [sub_add_cancel]))

theorem see_seq (p q) : A.see (p ≫ₐ q) = A.see q * A.see p := by
  have : A.showOnWire (p ≫ₐ q) = A.showOnWire p ≫ₐ A.showOnWire q := by
    simp only [showOnWire,Mor.seq_assoc,IsoA.hom_inv_seq]
  rw [see,this,L.liftArrow_seq]
  exact L.frame_good.seq ..

theorem mem (p) : A.see p ∈ B.model.onWord w.rows :=
  L.frame_good.mem ..

theorem see_rat {p} (r : X.Rat X p) : L.score.rat (A.see p) :=
  (L.frame_good.pres w).rat_iff.mpr ⟨_, A.rat.inv.seq (r.seq A.rat), rfl⟩

theorem see_rank (p) :
    L.score.rank (A.see p) = (len _).rk p * (L.wires.size w.baseObj)⁻¹ := by
  refine ((L.frame_good.pres w).rank _).trans ?_
  congr 1
  refine (L.liftArrow_rank _).trans ?_
  rw [showOnWire,(len _).rk_epic_seq A.arrow.inv_isIso.epic]
  exact (len _).rk_seq_monic _ A.arrow.hom_isIso.monic

set_option backward.isDefEq.respectTransparency.types false in
theorem see_pair (C : Camera L Y v) h p q :
    (A.pair C h).see (p ⊗ₐ q) = A.see p * C.see q := by
  have : (A.pair C h).showOnWire (p ⊗ₐ q) = L.wireTensor (A.showOnWire p) (C.showOnWire q) := by
    simp only [showOnWire,pair,IsoA.trans_hom,IsoA.trans_inv,Level.wireTensor,
      Mor.seq_assoc,tMap_seq]
    rfl
  rw [see,this,L.liftArrow_tensor]
  exact L.frame_good.pair ..

theorem see_advance (z) {p} (r : X.Rat X p) :
    (A.advance z).see ((L.D.translate false z).g.map p) = L.score.tr z (A.see p) := by
  let m := L.D.translate false z
  have : (A.advance z).showOnWire (m.g.map p) = m.arrow (A.showOnWire p) := by
    simp only [showOnWire,advance,IsoA.trans_hom,IsoA.trans_inv,
      Mor.seq_assoc,BasedAddMap.arrow,AF.map_seq]
    rfl
  symm
  refine ((L.frame_good.pres w).tr z ⟨_, A.rat.inv.seq (r.seq A.rat), rfl⟩).trans ?_
  rw [see,this]
  apply congrArg (B.put w)
  change L.arrowTr z (L.liftArrow (A.showOnWire p)) = _
  rw [Level.arrowTr,L.down_liftArrow]
end Camera
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
