module

public import OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Meal.Sauce
public import OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Meal.Station
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TieFine

/-!
# No discrepancy where the cap is inactive
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Meal

open _root_.CategoryTheory AG Space Wall Crewed Filter
variable {R : Roster} {S : Shape R} {O : Layer S} {T : Trait S}
    {Y : Model O T} {d : ℕ} {u : ℝ}

variable {M : Farm O}

/-- Price is the class of the dual stamp line. -/
def price (s : EStamp M.gd) : EPicR M.special.gd :=
  EPicR.pull M.gdSp (-EPicR.cls s.L)

lemma epTrans {k : Type} [CommRing k] {X Y Z : Space k}
    {G : GD X} {H : GD Y} {I : GD Z} {f : X ⟶ Y} {g : Y ⟶ Z}
    (a : G.Map H f) (b : H.Map I g) (v : EPicR I) :
    EPicR.pull (a.trans b) v = EPicR.pull a (EPicR.pull b v) :=
  GD.linePull_trans a b v

lemma garnished [StampAPI] {s r : EStamp M.gd}
    (air : r.stamp.Air M.gd) (day : M.Day d)
    (le : s.stamp.ideal ≤ r.stamp.ideal)
    {c : VDivR M.param} (hc : c.Eff)
    (test : ∀ y : M.param.Touch, 0 < y.eval c →
       r.stamp.ideal.val y.x ≠ ⊥ ∧ r.stamp.ideal.val y.x ≤ s.stamp.ideal.val y.x)
    {z : M.param.Touch} (hz : 0 < z.eval c) :
    Farm.Mild z (price s - price r) ∧ Farm.Mild z (-(price s - price r)) := by
  have reg := day.good.toRegular
  obtain ⟨p, eq⟩ := pour air le
  have sub : c.supp ⊆ QC.surjLocus p.hom := by
    intro x hx
    obtain ⟨x, rfl⟩ := day.sees hc hx
    obtain ⟨y, ey⟩ := day.center x
    rw [← ey] at hx ⊢
    obtain ⟨nz, le'⟩ := test y ((y.center_mem reg hc).mp hx)
    exact pours p eq nz le' _
  have shade := fee_escalates day.good hc
  have cl := isOpen_compl_iff.mp shade.isOpen
  have st : M.gd.Stable c.supp := by simpa using shade.stable.compl
  have zero (b : M.special.gd.Bill) (hb : z.center ⤳ ptMap M.spIncl b.pt) :
      b.eval (price s - price r) = 0 := by
    have mem := hb.mem_closed cl ((z.center_mem reg hc).mpr hz)
    have range := b.principal.range_subset (b.map.trans M.gdSp) cl st
      (by rw [ptMap_comp]; exact mem)
    have e := (ELine.cls_eq_iff _ _).mpr (poured p (b.map.trans M.gdSp) (range.trans sub))
    change b.charge (EPicR.pull b.map _) = _
    unfold price
    rw [map_sub, ← epTrans, ← epTrans, map_neg, map_neg, EPicR.pull_cls, EPicR.pull_cls]
    rw [show EPicR.cls _ = EPicR.cls _ from congrArg RealCoeff.of e, sub_self, map_zero]
  constructor
  · rintro x hx b rfl; exact (zero b hx).ge
  · rintro x hx b rfl; rw [map_neg, zero b hx, neg_zero]

lemma pull_price {N : Farm O} (f : N.Map M) (s : EStamp M.gd) :
    EPicR.pull f.special.gdMap (price s) = price (s.pull f.gdMap) := by
  have e : EPicR.pull (f.special.gdMap.trans M.gdSp) =
      EPicR.pull (N.gdSp.trans f.gdMap) := pull_eq_of_arr f.comm f.comm_arr
  rw [price, ← epTrans, e, epTrans, map_neg, EPicR.pull_cls]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Meal
