module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Coin
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.BoundBook

/-!
# Fees on the board
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} [House T] {A : T.Atlas} [Loft A]
  {c : Backdrop T} [c.Valid] {S : Static} {b : MountOp S B.R} [Braced b]
  (L : Loom c A b) (s : Side) {X Y : Shape c.sky} {i j : Alphabet}

theorem book_coach (p : Port i j) (x : (duo T).pred (b.spark i)) :
    (L.r s).book _ (b.coach (duo T) p x) = (L.r s).book _ x := by
  obtain ⟨k,g,rfl⟩ := p.exists_gate
  rw [b.coach_trans, b.coach_gate, b.coach_left, book_iso, book_iso, book_cyl]
  exact mass_spark T b k

def tab (i) := coin c b ((L.r s).book (b.spark i))

theorem tab_apply (x : Spot c b i) : L.tab s i x = (L.r s).book _ (raw x) := by
  rw [tab, coin_apply, book_total, neg_zero, EReal.coe_zero, add_zero]

def toll : Fee (field c b) where
  total := 0
  degree := L.tab s
  nonpos x := by rw [tab_apply]; exact (L.r s).book_nonpos _
  degree_push p x := by rw [tab_apply, raw_push, book_coach, tab_apply]
  static d := by
    rw [tab_apply, raw_st, book_apply, T.d_eq_zero.mpr (crumb_const T Braced.valid d _)]
    simp

theorem bill (d : Spot c b i) : (L.toll s).bill d = -T.d (L.r s).y (raw d) := by
  change -L.tab s i d = _
  rw [tab_apply,book_apply]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom
