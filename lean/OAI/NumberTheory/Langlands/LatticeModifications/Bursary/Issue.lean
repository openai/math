module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bursary.Bridge
public import OAI.NumberTheory.Langlands.LatticeModifications.Bursary.Refill
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkBase
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Pocket
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Continuing an annual plate across a width fiber

Annual address for the price: borrow to get above the target width,
pull back ordinary signed price. Then one may borrow any way: compare
by diamond with a loan fresh against both inventories and commuting
even on the nose (third, auxiliary payment).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bursary

open Supply PIT Filter
open scoped Ac Topology

variable {I : Type} {M : Machine I} {p : Lamps M}
variable {s : Station I} {y : Qty} {m : I → Marker} {A B D Y : I → Tokens}
variable {f : Coins M D} {g : Coins M Y}
variable [Serre.Available.{0}] {P : Plate p}

def cost (s : Station I) (m : I → Marker) (Q : Plate p) (A : I → Tokens) :
    Sb (bill s p m A) :=
  (purse s p m).fuse.cut fun i => Q.cut i (A i)

def Founded (s : Station I) (y : Qty) (P Q : Plate p) :=
  ∀ m A, Gentle s y m A →
    ∃ B D, ∃ (f : Coins M D), LoanHop s y m A B f ∧ Above s y B ∧ cost s m Q A = pre s m P A B f

theorem exists_founded (b : Aboard s p) (y : Qty) (P : Plate p) :
    ∃ Q, Founded s y P Q := by
  obtain ⟨table,r⟩ := exists_refill b.toAdjusted
  let z := fun i A => table i A (y-A.width)
  have (i : I) (A : Tokens) : ∃ f, Mint M i (z i A) f := by
    obtain ⟨f,g,_⟩ := mint_bank (b.wealth i) (M.bench i).S.bank_top (z i A)
    exact ⟨_,g⟩
  choose f k using this
  refine ⟨fun i A => (kick p (f i A) A).pull (P.signed i _ (Office.file M i (A ∪ z i A))),
    fun m A a => ?_⟩
  have v : Advance s A (need y A) (fun i => z i (A i)) :=
    r a.spare a.need_tendsto
  refine ⟨_,_,fun i => f i (A i),
    a.hop v.toTender (v.fits a) (.of_forall fun i => k i (A i)),v.le a,?_⟩
  rw [pre,arrow,price,← Fuse.cut_pull]
  rfl

variable [OpenWater]
namespace Founded

variable {Q : Plate p} (q : Founded s y P Q)
    (b : Aboard s p) (h : Squeeze s y y P P)
include q b h

theorem eq_of_above (a : Gentle s y m A) (l : Above s y A) {r} (v : Auth s A r) :
    cost s m Q A = price s m P A r := by
  obtain ⟨_,_,_,ab,_,e⟩ := q m A a
  exact e.trans (ab.pre_of_above b h l v)

theorem eq_pre (ab : LoanHop s y m A B f) (l : Above s y B) :
    cost s m Q A = pre s m P A B f := by
  obtain ⟨C,_,g,ac,o,e⟩ := q m A ab.left
  obtain ⟨table,t⟩ := exists_refill b.toAdjusted
  let R := fun i => B i ∪ C i
  let Z := fun i => table i (R i) (need y A i)
  have v : Advance s R (need y A) Z := t (ab.right.spare.union ac.right.spare)
    ab.left.need_tendsto
  have bZ : Advance s B (need y A) Z :=
    v.smaller (.of_forall fun _ => Finset.subset_union_left) (.of_forall fun _ => le_rfl)
  have cZ : Advance s C (need y A) Z :=
    v.smaller (.of_forall fun _ => Finset.subset_union_right) (.of_forall fun _ => le_rfl)

  obtain ⟨w,j,k,n⟩ := freshCoin b.wealth f g Z
  have nw : Coined s w := .of_forall n
  exact (e.trans (ac.same_pre b h o cZ nw k).symm).trans (ab.same_pre b h l bZ nw j)

theorem pays (ab : LoanHop s y m A B f) :
    (arrow s p m A B f).push (cost s m Q A) = cost s m Q B := by
  obtain ⟨table,t⟩ := exists_refill b.toAdjusted
  let Z := fun i => table i (B i) (need y A i)
  have v : Advance s B (need y A) Z := t ab.right.spare ab.left.need_tendsto
  obtain ⟨w,j,_,n⟩ := freshCoin b.wealth f f Z
  have nw : Coined s w := .of_forall n
  have aZ : Advance s A (need y A) Z := v.smaller ab.mono (.of_forall fun _ => le_rfl)
  have bZ : Advance s B (need y B) Z := v.smaller (.of_forall fun _ => le_rfl) ab.need
  have ha := ab.left.hop aZ.toTender (aZ.fits ab.left) nw
  have hb := ab.right.hop bZ.toTender (bZ.fits ab.right) nw
  rw [q.eq_pre b h ha (aZ.le ab.left), q.eq_pre b h hb (bZ.le ab.right)]
  exact ab.carry_pre b h v nw j

theorem signed (a : Gentle s y m A) {r} (v : Auth s A r) :
    price s m Q A r = cost s m Q A := by
  obtain ⟨l,t,f⟩ := a.root b.toAdjusted v
  have u : LoanHop s y m (fun i => (r i).root) A (fun i => (r i).fee) :=
    ⟨l,a,f,v.join,v.mono fun _ z => z.mint,t⟩
  rw [← q.pays b h u,arrow,cost,← Fuse.cut_push]
  rfl

theorem plain (a : Gentle s y m A) (l : Mark s y A m)
    (pa : ∀ᶠ i in s.U.f, (A i).Plain) : cost s m Q A = cost s m P A := by
  have v : Auth s A (fun i => Slip.penny M i (A i)) :=
    pa.mono fun _ w => Slip.penny_valid w
  rw [q.eq_of_above b h a l.width.le v,price,cost]
  congr 1
  funext i
  rw [Plate.signed,Slip.penny_map]
  change ((p i).eye.map (aid _)).push (P.cut i (A i)) = _
  rw [(p i).eye.map_aid,Mor.aid_push]

theorem renewal : Renewal s y P Q where
  strict a l _ _ u v :=
    even_iff.mpr ((q.eq_of_above b h a l u).symm.trans (q.signed b h a v).symm)
  pays {m A D} f a t k c r₁ r₂ v₁ v₂ := by
    have u := a.hop t k (f := f) c
    rw [even_iff,Fuse.cut_push]
    change (arrow s p m A _ f).push (price s m Q A r₁) = price s m Q _ r₂
    rw [q.signed b h a v₁,q.signed b h u.right v₂]
    exact q.pays b h u
  bump f a t k c l := by
    have u := a.hop t k (f := f) c
    rw [even_iff,Fuse.cut_push]
    exact (q.pays b h u).trans (q.plain b h u.right l.toMark l.plain)

end Founded

theorem bank : LoanBank where
  renew b h := by
    obtain ⟨_,q⟩ := exists_founded b _ _
    exact ⟨_,q.renewal b h⟩
  advance b a t := by
    obtain ⟨_,r⟩ := exists_refill b
    exact ⟨_,r a t⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Bursary
