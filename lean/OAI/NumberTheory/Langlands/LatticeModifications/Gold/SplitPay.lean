module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.YearPrint
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Register.SquareBox
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Register.Fiscal
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Readings

/-! # Factorization of price on split bills -/

@[expose] public section

noncomputable section
open Set Filter Topology

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold

open PIT Supply Custodian Custodian.Register Slots
variable {I : Type} {M : Machine I} {p : Lamps M} {h : Holders p}
  {X : Type*} {Y : Type*} {Z : Type*} {U : UFrame I} {book : Books h.gears}
  {A : I → Tokens}

lemma weight {e : U.Epoch} {W} {l : Booklet h book X}
    (u : l.Uses e W A) :
    ∀ᶠ t in U.f, (l.reg e A t).Fiscal (l.cost e A 1 t) ∧ l.cost e A 0 t = 0 := by
  filter_upwards [u.deep 0 le_rfl,u.deep 1 zero_le_one,u.fiscal] with t dz do' h
  obtain ⟨r,hr⟩ := h
  have one : l.cost e A 1 t = r := (hr.special.value do').trans (one_mul _)
  rw [one]
  exact ⟨hr,(hr.special.value dz).trans (zero_mul _)⟩

variable {s : PIT.Station I}
  {D : Deck s.U} {c : I → Vacuum.RateCard}
  {v : Almanac h book X Y Z}
  [PrintingKit] {a : X → ℝ} {b : Y → ℝ}
  (k : v.Print s D c) (z : PlainPage s A)

include k z

lemma split_pay (ha : SmallFee a) (hb : SmallFee b) :
    ∀ᶠ t in s.U.f, v.joint.cost D.epoch A (combined v.l v.r a b) t =
      v.east.cost D.epoch (words A v.T) 1 t * v.west.cost D.epoch (words A v.S) a t +
      v.west.cost D.epoch (words A v.S) 1 t * v.east.cost D.epoch (words A v.T) b t := by
  obtain ⟨d,hd,da⟩ := ha.bound
  obtain ⟨e,he,eb⟩ := hb.bound
  have use := k.entry z
  filter_upwards [k.square,z.fits,k.press.page z,
    (k.press.onSlots v.S).page (z.onSlots v.S), (k.press.onSlots v.T).page (z.onSlots v.T),
    use.joint.deep _ (add_nonneg hd he), weight use.west, weight use.east]
    with t sq fits J W E deep w e
  have cat : CatWords (words A v.S t) (words A v.T t) (A t) :=
    ⟨Slots.disjoint _ k.slots.disjoint,k.slots.union fits⟩
  exact (sq _ _ _ W E J cat.pay).value
    ⟨ha.nonneg,hb.nonneg,_,_,hd,he,deep,da,eb⟩ w.1 e.1

lemma split_west (ha : SmallFee a) :
    ∀ᶠ t in s.U.f, v.joint.cost D.epoch A (a ∘ v.l) t =
      v.east.cost D.epoch (words A v.T) 1 t * v.west.cost D.epoch (words A v.S) a t := by
  rw [show a ∘ v.l = combined v.l v.r a 0 by ext; exact (add_zero _).symm]
  filter_upwards [split_pay k z ha .zero, weight (k.entry z).east] with t h w
  rw [h,w.2,mul_zero,add_zero]

lemma split_east (hb : SmallFee b) :
    ∀ᶠ t in s.U.f, v.joint.cost D.epoch A (b ∘ v.r) t =
      v.west.cost D.epoch (words A v.S) 1 t * v.east.cost D.epoch (words A v.T) b t := by
  rw [show b ∘ v.r = combined v.l v.r 0 b by ext; exact (zero_add _).symm]
  filter_upwards [split_pay k z .zero hb, weight (k.entry z).west] with t h w
  rw [h,w.2,mul_zero,zero_add]

lemma split_add (ha : SmallFee a) (hb : SmallFee b) :
    ∀ᶠ t in s.U.f, v.joint.cost D.epoch A (combined v.l v.r a b) t =
      v.joint.cost D.epoch A (a ∘ v.l) t + v.joint.cost D.epoch A (b ∘ v.r) t := by
  filter_upwards [split_pay k z ha hb, split_west k z ha, split_east k z hb] with t h w e
  rw [h,w,e]

end OAI.NumberTheory.Langlands.LatticeModifications.Gold
